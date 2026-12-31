module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child1_cap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Associativity
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import SymplecticGeometry.AlgebraicTopology.Singular.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import TauCeti.Topology.Category.TopPair.ContinuousLinearEquiv
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map.quotient_betti_comparison.homology_pi_map_iso

public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance] MonoidalPreadditive.monoidalLinearInt
attribute [local instance high] ModuleCat.instLinear

/-- The relative cap product commutes with change of coefficients `ℤ → ℂ`: capping
the coefficient-changed class with the coefficient-changed homology class is the
coefficient change (in absolute homology of the first space) of the integral cap
product. -/
theorem singularCap_restrictScalarsHomologyMap (P : TopPair.{0}) (p q n : ℕ) (h : p + q = n)
    (α : P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) p)
    (z : ↥(TopPair.singularHomology P (ModuleCat.of ℤ (ULift.{0} ℤ)) n)) :
    (P.singularCap ℂ (ρ_ (ModuleCat.of ℂ ℂ)).inv (ρ_ (ModuleCat.of ℂ ℂ)).hom p q n h
        (((singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.2 p).hom α)).hom
        (SSetPair.restrictScalarsHomologyMap (Int.castRingHom ℂ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
          (TopPair.toSSetPair.obj P) n z) =
      (ConcreteCategory.hom
        (P.fst.restrictScalarsHomologyMap (Int.castRingHom ℂ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)) q))
        ((P.singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).hom p q n h α).hom z) := by
  classical
  let R := ModuleCat.restrictScalars.{0} (Int.castRingHom ℂ)
  let B := ModuleCat.of ℤ (ULift.{0} ℤ)
  let B' := ModuleCat.of ℂ ℂ
  let Q := TopPair.toSSetPair.obj P
  let g : B ⟶ R.obj B' := ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ)
  let C := P.singularChainComplex B
  let C' := P.singularChainComplex B'
  let D := P.singularCochainComplex B ℤ B
  let D' := P.singularCochainComplex B' ℂ B'
  let ch := singularRelativeCoefficientChange (Int.castRingHom ℂ) P
  let s := SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q
  have hg : ∀ x : ULift.{0} ℤ, g.hom x = (Int.castRingHom ℂ) x.down :=
    fun x => ModuleCat.uliftUnitToRestrictScalars_apply (Int.castRingHom ℂ) x
  have G : ∀ (S : ShortComplex (ModuleCat.{0} ℂ)), (S.map R).homologyπ ≫
      (S.mapHomologyIso R).hom = (S.mapCyclesIso R).hom ≫ R.map S.homologyπ :=
    fun S => CategoryTheory.ShortComplex.homologyπ_mapHomologyIso_hom S R
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((P.singularCochainComplex B ℤ B).homologyπ p)).1 inferInstance α
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
    ((P.singularChainComplex B).homologyπ n)).1 inferInstance z
  obtain ⟨a', ha', hΦa⟩ : ∃ a' : ((P.singularCochainComplex B' ℂ B').sc p).cycles,
      (((P.singularCochainComplex B' ℂ B').sc p).iCycles.hom a') =
        ((singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.1.f p).hom
          (((P.singularCochainComplex B ℤ B).sc p).iCycles.hom a) ∧
      ((singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.2 p).hom
          (((P.singularCochainComplex B ℤ B).homologyπ p).hom a) =
        (((P.singularCochainComplex B' ℂ B').homologyπ p).hom a') := by
    refine ⟨(((P.singularCochainComplex B' ℂ B').sc p).mapCyclesIso R).hom.hom
      ((HomologicalComplex.cyclesMap
        (singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.1 p).hom a), ?_, ?_⟩
    · have e := congrArg (fun t => t.hom
          ((HomologicalComplex.cyclesMap
            (singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.1 p).hom a))
        (((P.singularCochainComplex B' ℂ B').sc p).mapCyclesIso_hom_iCycles R)
      have e' := congrArg (fun t => t.hom a)
        (HomologicalComplex.cyclesMap_i
          (singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.1 p)
      exact e.trans e'
    · rw [(singularRelativeCoefficientChange (Int.castRingHom ℂ) P).2.2 p]
      have e := congrArg (fun t => t.hom a)
        (HomologicalComplex.homologyπ_naturality
          (singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.1 p)
      have e2 := congrArg (fun t => t.hom
          ((HomologicalComplex.cyclesMap
            (singularRelativeCoefficientChange (Int.castRingHom ℂ) P).1.1 p).hom a))
        (G ((P.singularCochainComplex B' ℂ B').sc p))
      exact (congrArg (fun x =>
        (((P.singularCochainComplex B' ℂ B').sc p).mapHomologyIso R).hom.hom x) e).trans e2
  set cc := (((P.singularChainComplex B').sc n).mapCyclesIso R).hom.hom
    ((HomologicalComplex.cyclesMap (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q)
      n).hom c) with hccdef
  have hcc : (((P.singularChainComplex B').sc n).iCycles.hom cc) =
      ((SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q).f n).hom
        (((P.singularChainComplex B).sc n).iCycles.hom c) := by
    have e := congrArg (fun t => t.hom
        ((HomologicalComplex.cyclesMap
          (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q) n).hom c))
      (((P.singularChainComplex B').sc n).mapCyclesIso_hom_iCycles R)
    have e' := congrArg (fun t => t.hom c)
      (HomologicalComplex.cyclesMap_i
        (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q) n)
    exact e.trans e'
  have hΦc : SSetPair.restrictScalarsHomologyMap (Int.castRingHom ℂ) g Q n
        (((P.singularChainComplex B).homologyπ n).hom c) =
      (((P.singularChainComplex B').homologyπ n).hom cc) :=
    ConcreteCategory.congr_hom (SSetPair.homologyπ_restrictScalarsHomologyMap
      (Int.castRingHom ℂ) g Q n) c
  -- Step A (one simplex, ambient): coefficient change commutes with the cap product
  -- The chain-level identity: capping the coefficient-changed cycle with the
  -- coefficient-changed cocycle is the coefficient change of the integral cap.
  have keyChain :
      (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q).f n ≫
        R.map (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
          ((ch.1.1.f p).hom
            ((D.iCycles p) a))) =
      TauCeti.ChainComplex.capChain ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
          ((D.iCycles p) a) ≫
        (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q := by
    have hg : ∀ x : ULift.{0} ℤ, g.hom x = (Int.castRingHom ℂ) x.down :=
      fun x => ModuleCat.uliftUnitToRestrictScalars_apply (Int.castRingHom ℂ) x
    -- The coefficient-changed cocycle, restricted back to the ambient space, is the
    -- integral cocycle postcomposed with `g` (the `hΨ` step of the Kronecker case).
    have hΨ : ((P.singularChainComplexπ B).f p ≫
          (D.iCycles p) a) ≫ g =
        (SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right).f p ≫
          R.map ((P.singularChainComplexπ B').f p ≫
            (ch.1.1.f p).hom
              ((D.iCycles p) a)) := by
      apply SSet.chainComplex_hom_ext
      intro σ
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have hx : x = x.down • (ULift.up 1 : ULift.{0} ℤ) := by
        apply ULift.ext
        exact (mul_one x.down).symm
      have e1 : ((Q.right.ιChainComplex (R := B) σ ≫
            ((P.singularChainComplexπ B).f p ≫
              (D.iCycles p) a)) ≫ g).hom (ULift.up 1) =
          (Int.castRingHom ℂ) ((((Q.right.ιChainComplex (R := B) σ ≫
              (P.singularChainComplexπ B).f p) ≫
            (D.iCycles p) a).hom (ULift.up 1)).down) :=
        (congrArg (fun t : B ⟶ R.obj B' => t.hom (ULift.up 1))
          (congrArg (· ≫ g) (Category.assoc _ _ _).symm)).trans (hg _)
      have e2 : (((Q.right.ιChainComplex (R := B) σ ≫
              (SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right).f p) ≫
            R.map ((P.singularChainComplexπ B').f p ≫
              (ch.1.1.f p).hom
                ((D.iCycles p) a))).hom (ULift.up 1)) =
          (Int.castRingHom ℂ) ((((Q.right.ιChainComplex (R := B) σ ≫
              (P.singularChainComplexπ B).f p) ≫
            (D.iCycles p) a).hom (ULift.up 1)).down) := by
        rw [SSet.ιChainComplex_restrictScalarsChainMap_f]
        have e3 : (((g ≫ R.map (Q.right.ιChainComplex (R := B') σ)) ≫
              R.map ((P.singularChainComplexπ B').f p ≫
                (ch.1.1.f p).hom
                  ((D.iCycles p) a))).hom (ULift.up 1)) =
            (((Q.right.ιChainComplex (R := B') σ ≫ (P.singularChainComplexπ B').f p) ≫
              (ch.1.1.f p).hom
                ((D.iCycles p) a)).hom 1) := by
          rw [ModuleCat.comp_apply, ModuleCat.comp_apply, hg]
          simp only [map_one]
          rfl
        rw [e3]
        exact ch.2.1 p
          ((D.iCycles p) a) σ
      have hshow1 : ((Q.right.ιChainComplex (R := B) σ ≫
            (((P.singularChainComplexπ B).f p ≫
              (D.iCycles p) a) ≫ g)).hom (ULift.up 1)) =
          (((Q.right.ιChainComplex (R := B) σ ≫ ((P.singularChainComplexπ B).f p ≫
              (D.iCycles p) a)) ≫ g).hom (ULift.up 1)) :=
        congrArg (fun t : B ⟶ R.obj B' => t.hom (ULift.up 1)) (Category.assoc _ _ _).symm
      have hshow2 : ((Q.right.ιChainComplex (R := B) σ ≫
            ((SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right).f p ≫
              R.map ((P.singularChainComplexπ B').f p ≫
                (ch.1.1.f p).hom
                  ((D.iCycles p) a)))).hom (ULift.up 1)) =
          (((Q.right.ιChainComplex (R := B) σ ≫
              (SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right).f p) ≫
            R.map ((P.singularChainComplexπ B').f p ≫
              (ch.1.1.f p).hom
                ((D.iCycles p) a)))).hom (ULift.up 1) :=
        congrArg (fun t : B ⟶ R.obj B' => t.hom (ULift.up 1)) (Category.assoc _ _ _).symm
      -- `h1 : F 1 = G 1`; extend to `x = x.down • 1` by `ℤ`-linearity of both sides.
      have h1 := (hshow1.trans e1).trans (hshow2.trans e2).symm
      have hleft : ((Q.right.ιChainComplex (R := B) σ ≫
            ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a)) ≫ g).hom (x.down • (ULift.up 1 : ULift.{0} ℤ)) =
          x.down • ((Q.right.ιChainComplex (R := B) σ ≫
            ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a)) ≫ g).hom (ULift.up 1) :=
        (by
          rw [← zsmul_eq_smul, ← zsmul_eq_smul]
          exact map_zsmul _ x.down _)
      have hright : (((Q.right.ιChainComplex (R := B) σ ≫
            (SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right).f p) ≫
            R.map ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))).hom
              (x.down • (ULift.up 1 : ULift.{0} ℤ))) =
          x.down • (((Q.right.ιChainComplex (R := B) σ ≫
            (SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right).f p) ≫
            R.map ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))).hom
              (ULift.up 1)) :=
        (by
          rw [← zsmul_eq_smul, ← zsmul_eq_smul]
          exact map_zsmul _ x.down _)
      rw [hx]
      exact hleft.trans ((congrArg (fun y => x.down • y) h1).trans hright.symm)
    -- The absolute (ambient space) form of the chain identity.
    have keyAbs :
        (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f n ≫
          R.map (TauCeti.ChainComplex.capChain ℂ
            (P.fst.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((P.singularChainComplexπ B').f p ≫
              (ch.1.1.f p).hom
                ((D.iCycles p) a))) =
        TauCeti.ChainComplex.capChain ℤ (P.fst.alexanderWhitneyDiagonal (ρ_ B).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
            ((P.singularChainComplexπ B).f p ≫
              (D.iCycles p) a) ≫
          (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q := by
      have htop : P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g =
          SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right :=
        TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap P.fst
          (Int.castRingHom ℂ) g
      have hfront : ∀ σ : (TopCat.toSSet.obj P.fst).obj (Opposite.op (SimplexCategory.mk p)),
          ((TopCat.toSSet.obj P.fst).ιChainComplex σ ≫
              ((P.singularChainComplexπ B).f p ≫
                (D.iCycles p) a)) ≫ g =
            g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex σ ≫
              ((P.singularChainComplexπ B').f p ≫
                (ch.1.1.f p).hom
                  ((D.iCycles p) a))) := by
        intro σ
        -- `hΨ` rewritten through the simplex inclusion, using `Q.right = toSSet.obj P.fst`.
        have h := congrArg (fun t : (Q.right.chainComplex B).X p ⟶ R.obj B' =>
          ((Q.right).ιChainComplex (R := B) σ) ≫ t) hΨ
        -- h : (ι ≫ (π ≫ iCycles)) ≫ g = ι ≫ (sTop ≫ R.map ...)
        calc ((TopCat.toSSet.obj P.fst).ιChainComplex σ ≫
              ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a)) ≫ g
            = ((Q.right).ιChainComplex (R := B) σ ≫
                ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a)) ≫ g := rfl
          _ = ((Q.right).ιChainComplex (R := B) σ) ≫
                ((SSet.restrictScalarsChainMap (Int.castRingHom ℂ) g Q.right).f p ≫
                  R.map ((P.singularChainComplexπ B').f p ≫
                    (ch.1.1.f p).hom ((D.iCycles p) a))) := h
          _ = g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex σ ≫
                ((P.singularChainComplexπ B').f p ≫
                  (ch.1.1.f p).hom ((D.iCycles p) a))) := by
              have hι := SSet.ιChainComplex_restrictScalarsChainMap_f (f := Int.castRingHom ℂ)
                (g := g) (X := Q.right) (x := σ)
              rw [← Category.assoc, hι, Category.assoc, ← Functor.map_comp]
              rfl
      refine SSet.chainComplex_hom_ext (fun σ ↦ ?_)
      rw [TopCat.ιChainComplex_restrictScalarsChainMap_f_assoc, ← Functor.map_comp,
        TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal,
        reassoc_of% (TopCat.ιChainComplex_capChain_alexanderWhitneyDiagonal (k := ℤ) P.fst
          (ρ_ B).inv (ρ_ B).hom p q n h
          ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a) σ),
        TopCat.ιChainComplex_restrictScalarsChainMap_f]
      -- Abbreviations for the goal terms
      set σf : (TopCat.toSSet.obj P.fst).obj (Opposite.op (SimplexCategory.mk p)) :=
        (ConcreteCategory.hom ((TopCat.toSSet.obj P.fst).map
          (SimplexCategory.subinterval 0 p (by omega)).op)) σ
      set σb : (TopCat.toSSet.obj P.fst).obj (Opposite.op (SimplexCategory.mk q)) :=
        (ConcreteCategory.hom ((TopCat.toSSet.obj P.fst).map
          (SimplexCategory.subinterval p q (by omega)).op)) σ
      -- State the two key facts by `have` with `show` to match the goal's exact shape.
      have hb : (TopCat.toSSet.obj P.fst).ιChainComplex σb ≫
            (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q =
          g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb) := by
        rw [TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap]
        exact SSet.ιChainComplex_restrictScalarsChainMap_f (Int.castRingHom ℂ) g
          (TopCat.toSSet.obj P.fst) σb
      have hf : ((TopCat.toSSet.obj P.fst).ιChainComplex σf ≫
            ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a)) ≫ g =
          g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
            ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) := by
        simpa [σf] using hfront σf
      -- The unitors normalise: (ρ X).inv ≫ (f ▷ 1) ≫ (ρ X).hom = f.
      have hn1 : ∀ (X : ModuleCat.{0} ℂ) (f : X ⟶ X),
          (ρ_ X).inv ≫ (f ▷ 𝟙_ (ModuleCat.{0} ℂ)) ≫ (ρ_ X).hom = f := fun _ _ => by simp
      have hn0 : ∀ (X : ModuleCat.{0} ℤ) (f : X ⟶ X),
          (ρ_ X).inv ≫ (f ▷ 𝟙_ (ModuleCat.{0} ℤ)) ≫ (ρ_ X).hom = f := fun _ _ => by simp
      -- Compute LHS: g ≫ R.map (ρ' ≫ F' ▷ 1 ≫ ρ' ≫ ιb')
      have hL : g ≫ R.map ((ρ_ B').inv ≫
            (((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
              ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) ▷
                𝟙_ (ModuleCat.{0} ℂ)) ≫ (ρ_ B').hom ≫
            (TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb) =
          g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
              ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) ≫
            R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb) := by
        have hcomp : (ρ_ B').inv ≫
            (((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
              ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) ▷
                𝟙_ (ModuleCat.{0} ℂ)) ≫ (ρ_ B').hom ≫
            (TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb =
            ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
              ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) ≫
            (TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb := by
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (· ≫ (TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb)
            (hn1 B' ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
              ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))))
        rw [hcomp, Functor.map_comp]
      -- Compute RHS: (ρ ≫ F ▷ 1 ≫ ρ ≫ g) ≫ R.map ιb'
      have hR : ((ρ_ B).inv ≫
            (((TopCat.toSSet.obj P.fst).ιChainComplex (R := B) σf ≫
              ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a)) ▷ 𝟙_ (ModuleCat.{0} ℤ)) ≫
            (ρ_ B).hom ≫ g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb)) =
          g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
              ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) ≫
            R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb) := by
        let X := (TopCat.toSSet.obj P.fst).ιChainComplex (R := B) σf ≫
            ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a)
        have h0 : (ρ_ B).inv ≫ (X ▷ 𝟙_ (ModuleCat.{0} ℤ)) ≫ (ρ_ B).hom = X := by
          simp [X]
        -- LHS = ((ρ.inv ≫ X ▷ 1) ≫ ρ.hom) ≫ g ≫ R.map ιb'
        show ((ρ_ B).inv ≫ (X ▷ 𝟙_ (ModuleCat.{0} ℤ)) ≫ (ρ_ B).hom) ≫ g ≫
            R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σb) = _
        rw [h0, ← Category.assoc]
        rw [show X ≫ g = g ≫ R.map ((TopCat.toSSet.obj P.fst).ιChainComplex (R := B') σf ≫
              ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) from hf]
        rw [Functor.map_comp]
        simp only [Category.assoc]
      rw [hL, hR]
    -- Pull the absolute identity back to the pair along `π`.
    apply (cancel_epi ((P.singularChainComplexπ B).f n)).1
    have hπ : (P.singularChainComplexπ B).f n ≫
          (SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q).f n =
        (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f n ≫
          R.map ((P.singularChainComplexπ B').f n) := by
      rw [TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap]
      exact SSetPair.chainComplexπ_f_restrictScalarsChainMap_f (Int.castRingHom ℂ) g Q n
    rw [← Category.assoc ((P.singularChainComplexπ B).f n), hπ]
    -- Goal: (sTop ≫ R.map π') ≫ R.map cap₁ = π ≫ cap₀ ≫ sTop_q
    -- Step 1: reassociate LHS
    have hassoc : ((TopPair.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f n ≫
          R.map ((P.singularChainComplexπ B').f n)) ≫
          R.map (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((ch.1.1.f p).hom ((D.iCycles p) a))) =
        (TopPair.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f n ≫
          (R.map ((P.singularChainComplexπ B').f n) ≫
            R.map (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
              ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
              ((ch.1.1.f p).hom ((D.iCycles p) a)))) := Category.assoc _ _ _
    -- Step 2: R.map π' ≫ R.map cap = R.map (π' ≫ cap) = R.map (cap ∘ (π_p ≫ ch))
    have hmapc : R.map ((P.singularChainComplexπ B').f n) ≫
          R.map (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((ch.1.1.f p).hom ((D.iCycles p) a))) =
        R.map (TauCeti.ChainComplex.capChain ℂ (P.fst.alexanderWhitneyDiagonal (ρ_ B').inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
          ((P.singularChainComplexπ B').f p ≫ (ch.1.1.f p).hom ((D.iCycles p) a))) := by
      rw [← Functor.map_comp]
      congr 1
      exact TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℂ
        (ρ_ B').inv (ρ_ B').hom p q n h ((ch.1.1.f p).hom ((D.iCycles p) a))
    -- Step 3: RHS rewrite π ≫ cap = cap ∘ (π_p ≫ ic)
    have hnatZ : (P.singularChainComplexπ B).f n ≫
          TauCeti.ChainComplex.capChain ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
            ((D.iCycles p) a) =
        TauCeti.ChainComplex.capChain ℤ (P.fst.alexanderWhitneyDiagonal (ρ_ B).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
          ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a) :=
      TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℤ
        (ρ_ B).inv (ρ_ B).hom p q n h ((D.iCycles p) a)
    refine Eq.trans hassoc ?_
    refine Eq.trans (congrArg (fun t => (TopPair.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f n ≫ t) hmapc) ?_
    -- goal: sTop ≫ R.map (capChain ℤ-side amb) = π ≫ cap₀ ≫ sTop_q
    -- rewrite RHS using hnatZ: π ≫ cap₀ = capChain ℤ-side amb
    rw [← Category.assoc ((P.singularChainComplexπ B).f n)]
    rw [show (P.singularChainComplexπ B).f n ≫
        TauCeti.ChainComplex.capChain ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
          ((D.iCycles p) a) =
        TauCeti.ChainComplex.capChain ℤ (P.fst.alexanderWhitneyDiagonal (ρ_ B).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
          ((P.singularChainComplexπ B).f p ≫ (D.iCycles p) a) from hnatZ]
    exact keyAbs
  have hcapC : (P.singularCap ℂ (ρ_ B').inv (ρ_ B').hom p q n h
        (((P.singularCochainComplex B' ℂ B').homologyπ p).hom a')).hom
        (((P.singularChainComplex B').homologyπ n).hom cc) =
      (((TopCat.toSSet.obj P.fst).chainComplex B').homologyπ q).hom
        ((TauCeti.ChainComplex.capCycles ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h a').hom cc) :=
    ConcreteCategory.congr_hom
      (TopPair.singularCap_homologyπ P ℂ (ρ_ B').inv (ρ_ B').hom p q n h a') cc
  have hcapZ : (P.singularCap ℤ (ρ_ B).inv (ρ_ B).hom p q n h
        (((P.singularCochainComplex B ℤ B).homologyπ p).hom a)).hom
        (((P.singularChainComplex B).homologyπ n).hom c) =
      (((TopCat.toSSet.obj P.fst).chainComplex B).homologyπ q).hom
        ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c) :=
    ConcreteCategory.congr_hom
      (TopPair.singularCap_homologyπ P ℤ (ρ_ B).inv (ρ_ B).hom p q n h a) c
  have hrestr : (P.fst.restrictScalarsHomologyMap (Int.castRingHom ℂ) g q).hom
        (((TopCat.toSSet.obj P.fst).chainComplex B).homologyπ q
          ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c)) =
      (((TopCat.toSSet.obj P.fst).chainComplex B').homologyπ q).hom
        (((((TopCat.toSSet.obj P.fst).chainComplex B').sc q).mapCyclesIso R).hom.hom
          ((HomologicalComplex.cyclesMap (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g)
            q).hom ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
              ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c))) := by
    have e := ConcreteCategory.congr_hom
      (TopCat.homologyπ_restrictScalarsHomologyMap P.fst (Int.castRingHom ℂ) g q)
      ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c)
    exact e
  have hcyc : (TauCeti.ChainComplex.capCycles ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h a').hom cc =
      (((((TopCat.toSSet.obj P.fst).chainComplex B').sc q).mapCyclesIso R).hom.hom
        ((HomologicalComplex.cyclesMap (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g)
          q).hom ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c))) := by
    apply (ModuleCat.mono_iff_injective
      (((TopCat.toSSet.obj P.fst).chainComplex B').sc q).iCycles).1 inferInstance
    have eL := ConcreteCategory.congr_hom
      (TauCeti.ChainComplex.capCycles_i (P.alexanderWhitneyDiagonal (ρ_ B').inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h a') cc
    have eR1 := congrArg (fun t => t.hom
        ((HomologicalComplex.cyclesMap (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g)
          q).hom ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c)))
      ((((TopCat.toSSet.obj P.fst).chainComplex B').sc q).mapCyclesIso_hom_iCycles R)
    have eR2 := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g) q)
      ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c)
    have eR3 := ConcreteCategory.congr_hom
      (TauCeti.ChainComplex.capCycles_i (P.alexanderWhitneyDiagonal (ρ_ B).inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a) c
    have ekey := congrArg
      (fun t => t.hom (((P.singularChainComplex B).sc n).iCycles.hom c)) keyChain
    -- chain the steps explicitly with `Eq.trans`
    have h1 := eL
    -- h1 : iCycles.hom (capCycles ℂ ... cc) = capChain ℂ ... (iCycles a') ...
    have h1' : (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((D'.iCycles p) a')).hom
            (((P.singularChainComplex B').sc n).iCycles.hom cc) =
        (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((ch.1.1.f p).hom ((D.iCycles p) a))).hom
            (((SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q).f n).hom
              (((P.singularChainComplex B).sc n).iCycles.hom c)) := by
      have ha'' : (D'.iCycles p) a' = (ch.1.1.f p).hom ((D.iCycles p) a) := ha'
      rw [ha'', hcc]
    have h2 : (R.map (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((ch.1.1.f p).hom ((D.iCycles p) a)))).hom
            (((SSetPair.restrictScalarsChainMap (Int.castRingHom ℂ) g Q).f n).hom
              (((P.singularChainComplex B).sc n).iCycles.hom c)) =
        ((P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q).hom
            ((TauCeti.ChainComplex.capChain ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
              ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
              ((D.iCycles p) a)).hom
              (((P.singularChainComplex B).sc n).iCycles.hom c)) := by
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply] at ekey
      -- ekey: (R.map cap₁).hom (...) = (sTop_q).hom (...).  Convert the RHS via map_apply.
      have hconv : ∀ (x : ↑(((P.singularChainComplex B').X n))),
          (R.map (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((ch.1.1.f p).hom ((D.iCycles p) a)))).hom x =
          (TauCeti.ChainComplex.capChain ℂ (P.alexanderWhitneyDiagonal (ρ_ B').inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B').hom) p q n h
            ((ch.1.1.f p).hom ((D.iCycles p) a))).hom x := by
        intro x
        exact ModuleCat.restrictScalars.map_apply (Int.castRingHom ℂ) _ x
      exact (ekey.symm.trans (hconv _)).symm
    have h3 : ((P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q).hom
            ((TauCeti.ChainComplex.capChain ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
              ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h
              ((D.iCycles p) a)).hom
              (((P.singularChainComplex B).sc n).iCycles.hom c)) =
        ((P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q).hom
            ((((TopCat.toSSet.obj P.fst).chainComplex B).sc q).iCycles.hom
              ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
                ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c)) := by
      simp only [ModuleCat.comp_apply] at eR3
      have eR3' := eR3.symm
      exact congrArg (fun t => ((P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q).hom t) eR3'
    have h4 : ((P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g).f q).hom
            ((((TopCat.toSSet.obj P.fst).chainComplex B).sc q).iCycles.hom
              ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
                ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom c)) =
        (((TopCat.toSSet.obj P.fst).chainComplex B').sc q).iCycles.hom
            (((((TopCat.toSSet.obj P.fst).chainComplex B').sc q).mapCyclesIso R).hom.hom
              ((HomologicalComplex.cyclesMap
                (P.fst.restrictScalarsChainMap (Int.castRingHom ℂ) g) q).hom
                ((TauCeti.ChainComplex.capCycles ℤ (P.alexanderWhitneyDiagonal (ρ_ B).inv)
                  ((TopCat.toSSet.obj P.fst).chainComplexPairing (ρ_ B).hom) p q n h a).hom
                  c))) := (eR1.trans eR2).symm
    exact h1.trans (h1'.trans (h2.trans (h3.trans h4)))
  rw [hΦa]
  refine (congrArg _ hΦc).trans ?_
  rw [hcapC, hcapZ, hrestr, hcyc]

end HodgeAtoms

