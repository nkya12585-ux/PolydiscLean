# Manuscript to Lean index

Line numbers refer to the manuscript before the formalization note was added after Appendix A. The notation in the second column follows the LaTeX labels. For the entry on open-set tails, the linked files give the alternative argument described in the [scope notes](PROOF_GAPS.md). Exact declaration locations and dependencies appear in the [audit](FORMALIZATION_REPORT.md).

| Line | Label | Files and declarations |
| ---: | --- | --- |
| 125 | eq:push | [BoundaryPullback](PolydiscLean/BoundaryPullback.lean) `pushforward_for_holomorphic_tests` |
| 146 | th:two | [TheoremTwo](PolydiscLean/TheoremTwo.lean) `theorem_two` |
| 154 | eq:essential | [BidiscEssential](PolydiscLean/BidiscEssential.lean) `eq_essential` [DyadicDistance](PolydiscLean/DyadicDistance.lean) |
| 199 | eq:bound | [PolydiscWindowTest](PolydiscLean/PolydiscWindowTest.lean) `oneCoordinateTestPowerConstant_eq_polar` [CanonicalBoundaryTest](PolydiscLean/CanonicalBoundaryTest.lean) `discWindow_endpoint_bound` |
| 211 | th:all | [CanonicalBoundaryTest](PolydiscLean/CanonicalBoundaryTest.lean) `oneCoordinate_boundary_law` [QuantitativeTheoremAll](PolydiscLean/QuantitativeTheoremAll.lean) `analyticCompPower_criterion` |
| 268 | th:open | [TheoremOpen](PolydiscLean/TheoremOpen.lean) `theorem_open` `OpenExample` |
| 335 | eq:max | [ArcDilation](PolydiscLean/ArcDilation.lean) `eq_max` |
| 370 | eq:pin | [BoundaryPeaks](PolydiscLean/BoundaryPeaks.lean) `boundary_peak_pin` |
| 373 | eq:pout | [PolarTesting](PolydiscLean/PolarTesting.lean) `polar_pout_of_testing` [PolydiscWindowPeaks](PolydiscLean/PolydiscWindowPeaks.lean) `polynomialWindowPeak_pout` |
| 381 | eq:rand | [HardyRandomization](PolydiscLean/HardyRandomization.lean) `eq_rand` |
| 453 | eq:area | [PolydiscArea](PolydiscLean/PolydiscArea.lean) `eq_area` [VectorArea](PolydiscLean/VectorArea.lean) `eq_area_vector_bounded` |
| 477 | eq:sep | [PolydiscWindowPeaks](PolydiscLean/PolydiscWindowPeaks.lean) `polynomialWindowPeak_separation_pullback` |
| 502 | eq:sub | [CellAverage](PolydiscLean/CellAverage.lean) `cell_average_squared` |
| 516–520 | eq:input，eq:key | [TheoremAllSufficiency](PolydiscLean/TheoremAllSufficiency.lean) `mesh_finset_slice_bound` `mesh_countable_slice_bound` `single_cell_slice_bound` |
| 592 | th:tail | [TheoremTailComplete](PolydiscLean/TheoremTailComplete.lean) `tail_power_uniform` `theorem_tail` |
| 672 | lem:rect | [LemmaRect](PolydiscLean/LemmaRect.lean) `lemma_rect` [RectanglePower](PolydiscLean/RectanglePower.lean) `rectanglePower_le_window` |
| 762 | cor:kernel | [CorKernel](PolydiscLean/CorKernel.lean) `cor_kernel` |
| 823 | cor:faces | [CorFaces](PolydiscLean/CorFaces.lean) `cor_faces` |
| 872 | prop:finite | [PropFinite](PolydiscLean/PropFinite.lean) `prop_finite` |
| 962 | lem:ortho | [Counterexample/PathOrtho](PolydiscLean/Counterexample/PathOrtho.lean) `ortho` |
| 991 | lem:countpaths | [Counterexample/CountPaths](PolydiscLean/Counterexample/CountPaths.lean) `countpaths` |
| 1016 | lem:fourier | [Counterexample/FourierEstimate](PolydiscLean/Counterexample/FourierEstimate.lean) `fourier_estimate` [TreeFullEstimate](PolydiscLean/TreeFullEstimate.lean) `tree_full_estimate` |
| 1075 | cor:measure | [CorMeasure](PolydiscLean/CorMeasure.lean) `cor_measure` |
| 1110 | prop:disc | [PropDisc](PolydiscLean/PropDisc.lean) `prop_disc` [DiscEventually](PolydiscLean/DiscEventually.lean) `prop_disc_eventually` |
| 1127 | lem:phase | [LemmaPhase](PolydiscLean/LemmaPhase.lean) `lemma_phase` |
| 1276 | lem:insert | [LemmaInsert](PolydiscLean/LemmaInsert.lean) `lemma_insert` [DiscEventually](PolydiscLean/DiscEventually.lean) `closed_strip` |
| 1532 | cor:reflect | [CorReflect](PolydiscLean/CorReflect.lean) `cor_reflect` |
| 1572 | th:sch | [TheoremSch](PolydiscLean/TheoremSch.lean) `theorem_sch` `theorem_sch_estimate` [TheoremSchComp](PolydiscLean/TheoremSchComp.lean) `theorem_sch_comp` |
| 1711 | eq:count | [SchCount](PolydiscLean/SchCount.lean) `schCount` |
| 1731 | cor:weak | [CorWeak](PolydiscLean/CorWeak.lean) `cor_weak` `cor_weak_estimate` [CorWeakComp](PolydiscLean/CorWeakComp.lean) `cor_weak_comp` |
| 1779 | cor:pairs | [CorPairs](PolydiscLean/CorPairs.lean) `cor_pairs` [CorPairsEstimate](PolydiscLean/CorPairsEstimate.lean) `cor_pairs_estimate` |
| 1813 | cor:vanish | [CorVanish](PolydiscLean/CorVanish.lean) `cor_vanish` `cor_weak_vanish` |
| 1824 | eq:packing | [EqPacking](PolydiscLean/EqPacking.lean) `eq_packing` |
| 1858 | cor:allp | [CorAllP](PolydiscLean/CorAllP.lean) `cor_allp` |
| 1881 | eq:opentail | [PackEmbedding](PolydiscLean/PackEmbedding.lean) `packEmbedding` [PackCollar](PolydiscLean/PackCollar.lean) `packCollar` |
| 1903 | cor:weakall | [CorWeakAll](PolydiscLean/CorWeakAll.lean) `cor_weakall` |
| 1925 | Hilbert–Schmidt | [HilbertSchmidtIdentity](PolydiscLean/HilbertSchmidtIdentity.lean) `hilbert_schmidt_identity` `identity_not_schatten` |
| 1938 | sec:appendix | [TreeRectangle](PolydiscLean/TreeRectangle.lean) `tree_rectangle` |
