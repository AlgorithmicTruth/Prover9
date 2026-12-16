help:
	@echo See README.make

all:
	cd ladr         && $(MAKE) lib
	cd mace4.src    && $(MAKE) all
	cd provers.src  && $(MAKE) all
	cd apps.src     && $(MAKE) all
	/bin/cp -p utilities/* bin
	@echo ""
	@echo "**** Now try 'make test1'. ****"
	@echo ""

ladr lib:
	cd ladr         && $(MAKE) lib

test1:
	bin/prover9 -f prover9.examples/x2.in < /dev/null | bin/prooftrans parents_only
	@echo ""
	@echo "**** If you see a proof, prover9 is probably okay. ****"
	@echo "**** Next try 'make test2'. ****"
	@echo ""

test2:
	bin/mace4 -v0 -f mace4.examples/group2.in | bin/interpformat tabular
	@echo ""
	@echo "**** If you see a group table, mace4 is probably okay. ****"
	@echo "**** Next try 'make test3'. ****"
	@echo ""

test3:
	bin/mace4 -n3 -m -1 < apps.examples/qg.in | bin/interpformat | bin/isofilter
	@echo ""
	@echo "*** If you see 5 interpretations, the apps are probably okay. ***"
	@echo "**** Next try 'make test4'. ****"
	@echo ""

test4:
	@echo "---- PUZ001-1 (CNF) ----"
	@bin/prover9 -f tptp.examples/PUZ001-1.p < /dev/null 2>&1 | grep "SZS status"
	@echo "---- PUZ001+1 (FOF) ----"
	@bin/prover9 -f tptp.examples/PUZ001+1.p < /dev/null 2>&1 | grep "SZS status"
	@echo "---- ladr_to_tptp: predicate <= in FOF ----"
	@bin/ladr_to_tptp < prover9.examples/partial_order_le.in 2>/dev/null | \
	  grep -E 'tptp0\(A,A\)|tptp0\(X0,X1\)|tptp0\(a,b\)' | wc -l | \
	  grep -q '^ *3$$' && echo "PASS: <= remapped in CNF and FOF" || \
	  (echo "FAIL: predicate <= not remapped in FOF"; exit 1)
	@echo ""
	@echo "**** Expected: Unsatisfiable, Theorem, PASS ****"
	@echo "**** If all match, TPTP mode is okay. ****"
	@echo "**** Next try 'make test5'. ****"
	@echo ""

test5:
	@bin/prover9 -f prover9.examples/sine_test.in < /dev/null 2>&1 | sed -n '/SInE:/p; /PROOF/,/end of proof/p'
	@echo ""
	@echo "**** If you see SInE stats and a proof, SInE in LADR mode is okay. ****"
	@echo "**** Next try 'make test6'. ****"
	@echo ""

test6:
	@echo "---- mace4 TPTP: PUZ001+1 (should GaveUp - no countermodel) ----"
	@bin/mace4 -tptp -t 5 -N 10 -f tptp.examples/PUZ001+1.p < /dev/null 2>&1 | grep "SZS status"
	@echo "---- mace4 TPTP: GRP001+1 (should CounterSatisfiable) ----"
	@bin/mace4 -tptp -t 5 -N 10 -f tptp.examples/GRP001+1.p < /dev/null 2>&1 | grep "SZS status"
	@echo ""
	@echo "**** Expected: GaveUp, CounterSatisfiable ****"
	@echo "**** If both match, mace4 TPTP mode is okay. ****"
	@echo "**** Next try 'make test7'. ****"
	@echo ""

test7:
	@test.src/distinctness_test.sh bin/prover9
	@echo ""
	@echo "**** Distinctness/numeral-unification regression matrix. ****"
	@echo ""
	@echo "*** All of the programs are in ./bin, and they can be copied anywhere you like. ***"
	@echo ""

clean:
	cd ladr             && $(MAKE) realclean
	cd apps.src         && $(MAKE) realclean
	cd mace4.src        && $(MAKE) realclean
	cd provers.src      && $(MAKE) realclean

realclean:
	$(MAKE) clean
	/bin/rm -f bin/*

pgo-merge:
	xcrun llvm-profdata merge -output=pgo_data/default.profdata pgo_data/*.profraw 2>/dev/null || \
	llvm-profdata merge -output=pgo_data/default.profdata pgo_data/*.profraw

pgo-clean:
	/bin/rm -rf pgo_data


# The following cleans up, then makes a .tar.gz file of the current
# directory, leaving it in the parent directory.  (Gnu make only.)

DIR = $(shell basename $(PWD))

dist:
	$(MAKE) realclean
	cd .. && tar cvf $(DIR).tar $(DIR)
	gzip -f ../$(DIR).tar
	ls -l ../$(DIR).tar.gz
