module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_caps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.squares
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
public noncomputable section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology
open HodgeAtoms.Stack Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ
set_option quotPrecheck false
local notation "Base(" G ")" => StackOver.ofSlice (G).val (G).property.1 (G).property.2
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S₀)) inferInstance _ _ _

/-- Product evaluation with projections over every test scheme and a new evaluation on the
product slice, ready for the next exterior multiplication. -/
theorem bigJFixed_product_cut_all (L₀ R₀ : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L₀.over.hom] [SmoothOfRelativeDimension E R₀.over.hom] :
    let L := L₀.over
    let R := R₀.over
    ∀ {X C P : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
      (hC : IsSeparatedDMFiniteType C) (hP : IsSeparatedDMFiniteType P)
      (p₁ : StackOver.Hom P X) (p₂ : StackOver.Hom P C)
      (xy : IsTwoCartesian p₁.left p₂.left X.toBase C.toBase)
      (f : StackOver.Hom X (schemeOverStack L)) (g : StackOver.Hom C (schemeOverStack R))
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (_ : dmFiniteTypeProperStacks.IsProperStack P)
      (H : FppfSliceStack S₀) (hH : IsSeparatedDMFiniteType (Base(H)))
      (prH : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      {MH : Over (AlgSpace.ofScheme.obj S₀)} (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
      (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
      {dH : _} (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH)
      (ρH : StackOver.Hom P (Base(H))) (hρH : IsProperMorphismDMStacks hP hH ρH)
      (_ : ρH.left.IsFiberwiseEquiv)
      (_ : dmFiniteTypeProperStacks.IsProperStack X)
      (K : FppfSliceStack S₀) (hK : IsSeparatedDMFiniteType (Base(K)))
      (prK : dmFiniteTypeProperStacks.IsProperStack (Base(K)))
      {MK : Over (AlgSpace.ofScheme.obj S₀)} (πK : StackOver.Hom (Base(K)) (StackOver.ofAlgSpace MK))
      (hcK : coarseModuliSpaceDMStack (Base(K)) hK.1 hK.2.1 hK.2.2 MK.left πK.left)
      {dK : _} (hdK : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) K K
        (trivialCoherentAction (yonedaGrp.obj Tgrp) K.val) (𝟙 _) dK)
      (ρK : StackOver.Hom X (Base(K))) (hρK : IsProperMorphismDMStacks hX hK ρK)
      (evK : StackOver.Hom (Base(K)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj L)))
      (_ : ∀ x, (f.left.app ⟨op S₀⟩).toFunctor.obj x =
        (evK.left.app ⟨op S₀⟩).toFunctor.obj ((ρK.left.app ⟨op S₀⟩).toFunctor.obj x))
      (_ : dmFiniteTypeProperStacks.IsProperStack C)
      (D' : FppfSliceStack S₀) (hD : IsSeparatedDMFiniteType (Base(D')))
      (prD : dmFiniteTypeProperStacks.IsProperStack (Base(D')))
      {MD : Over (AlgSpace.ofScheme.obj S₀)} (πD : StackOver.Hom (Base(D')) (StackOver.ofAlgSpace MD))
      (hcD : coarseModuliSpaceDMStack (Base(D')) hD.1 hD.2.1 hD.2.2 MD.left πD.left)
      {dD : _} (hdD : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) D' D'
        (trivialCoherentAction (yonedaGrp.obj Tgrp) D'.val) (𝟙 _) dD)
      (ρD : StackOver.Hom C (Base(D'))) (hρD : IsProperMorphismDMStacks hC hD ρD)
      (evD : StackOver.Hom (Base(D')) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj R)))
      (_ : ∀ x, (g.left.app ⟨op S₀⟩).toFunctor.obj x =
        (evD.left.app ⟨op S₀⟩).toFunctor.obj ((ρD.left.app ⟨op S₀⟩).toFunctor.obj x)),
    ∃ (T₀ : SmoothProjectiveComplexVariety) (l : T₀.over ⟶ L) (r : T₀.over ⟶ R)
      (test : StackOver.Hom P (schemeOverStack T₀.over))
      (evH : StackOver.Hom (Base(H)) (schemeOverStack T₀.over)),
      SmoothOfRelativeDimension (D+E) T₀.over.hom ∧ IsPullback l.left r.left L.hom R.hom ∧
      (∀ z, (test.left.app ⟨op S₀⟩).toFunctor.obj z =
        (evH.left.app ⟨op S₀⟩).toFunctor.obj ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z)) ∧
      (∀ z, let t := ((evH.left.app ⟨op S₀⟩).toFunctor.obj
          ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as
        t ≫ l.left = ((f.left.app ⟨op S₀⟩).toFunctor.obj ((p₁.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as ∧
        t ≫ r.left = ((g.left.app ⟨op S₀⟩).toFunctor.obj ((p₂.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as) ∧
      (∀ V z, let t := ((test.left.app V).toFunctor.obj z).down.as
        t ≫ l.left = ((f.left.app V).toFunctor.obj ((p₁.left.app V).toFunctor.obj z)).down.as ∧
        t ≫ r.left = ((g.left.app V).toFunctor.obj ((p₂.left.app V).toFunctor.obj z)).down.as) ∧
    let T := T₀.over
    let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
        ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    let cmpH := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap T (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id T)
    let rH := cmpH.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH πH hcH evH).val).hom
    let cmpK := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L)
    let rK := cmpK.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hK πK hcK evK).val).hom
    let cmpD := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap R (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id R)
    let rD := cmpD.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hD πD hcD evD).val).hom
    let f₀ := p₁
    let g₀ := p₂
    let ZH := trivialEquivariantDMStack H hH 1
    let ZK := trivialEquivariantDMStack K hK 1
    let ZD := trivialEquivariantDMStack D' hD 1
    let IX := Σ i, rationalChowGroup X.X i
    let JC := Σ j, rationalChowGroup C.X j
    let left := fun i : IX => localizedHomogeneousChowClass ZK i.1
      (trivialEquivariantChowLift 1 K hK hdK i.1 (chowProperPushforward ℂ i.1 hX hK ρK hρK i.2))
    let right := fun j : JC => localizedHomogeneousChowClass ZD j.1
      (trivialEquivariantChowLift 1 D' hD hdD j.1 (chowProperPushforward ℂ j.1 hC hD ρD hρD j.2))
    let matchLift := fun (i : IX) (j : JC) => localizedHomogeneousChowClass ZH (i.1+j.1)
      (trivialEquivariantChowLift 1 H hH hdH _ (chowProperPushforward ℂ _ hP hH ρH hρH
        ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i.1 j.1).exists.choose i.2 j.2)))
    ∃ (U : Subalgebra Λ (Cap(ZH) × Cap(ZK))) (V : Subalgebra Λ (Cap(ZH) × Cap(ZD))),
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f₀.left
            (stackFiniteLocallyFree_pullback ρK.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZK (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp K dK hdK).left G) k) ∈ U) ∧
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(D')).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₀.left
            (stackFiniteLocallyFree_pullback ρD.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZD (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp D' dD hdD).left G) k) ∈ V) ∧
      ∀ (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      let tH := (A.map (pull l).toRingHom * B.map (pull r).toRingHom).map
        (ordinaryCohomologyPullback ℂ rH).toRingHom
      let tK := A.map (ordinaryCohomologyPullback ℂ rK).toRingHom
      let tD := B.map (ordinaryCohomologyPullback ℂ rD).toRingHom
      ∀ α ∈ U, ∀ β ∈ V, ∀ i j,
        bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
          (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff
            (α.1 (β.1 (matchLift i j)))) tH =
          bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
            (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (α.2 (left i))) tK *
           bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
            (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 (right j))) tD := by
  intro L R X C P hX hC hP p₁ p₂ xy f g coeff
    prP H hH prH MH πH hcH dH hdH ρH hρH eqvH
    prX K hK prK MK πK hcK dK hdK ρK hρK evK heK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD heD
  let T : Over S₀ := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
  let l : T ⟶ L := Over.homMk (pullback.fst L.hom R.hom) rfl
  let r : T ⟶ R := Over.homMk (pullback.snd L.hom R.hom) pullback.condition.symm
  have sq : IsPullback l.left r.left L.hom R.hom := IsPullback.of_hasPullback _ _
  obtain ⟨ti,tp,ts,_⟩ := bigJFixed_product_target L₀ R₀ (D := D) (m := E) l r sq
  let : Smooth T.hom := ts.smooth
  let T₀ : SmoothProjectiveComplexVariety := { scheme := T.left, structureMap := T.hom }
  let : IsLocallyNoetherian T.left := LocallyOfFiniteType.isLocallyNoetherian T.hom
  let : LocallyOfFiniteType (T.left ↘ S₀) := inferInstanceAs (LocallyOfFiniteType T.hom)
  have hL : IsSeparatedDMFiniteType (schemeOverStack L) := schemeStackOver_dm_ft _
  have hR : IsSeparatedDMFiniteType (schemeOverStack R) := schemeStackOver_dm_ft _
  have hT : IsSeparatedDMFiniteType (schemeOverStack T) := schemeStackOver_dm_ft _
  let x := schemeOverStackMap l
  let y := schemeOverStackMap r
  have prod : IsTwoCartesian x.left y.left (schemeOverStack L).toBase (schemeOverStack R).toBase := by
    have base (G : Over S₀) : (schemeOverStack G).toBase = schemeStackMap G.hom := by
      change HodgeAtoms.Stack.ofPresheafHom (Spaces.AlgSpace.ofScheme.map G.hom).hom =
        HodgeAtoms.schemeStackMap G.hom
      rw [schemeStackMap_def, Spaces.AlgSpace.ofScheme_map_hom]
      rfl
    rw [base,base]
    unfold x y
    rw [schemeOverStackMap_left,schemeOverStackMap_left]
    exact schemePullbackIsTwoCartesian sq
  obtain ⟨test,⟨c₁⟩,⟨c₂⟩,pts⟩ := bigJFixed_product_map x y prod l r
    (schemeOverStackMap_left l) (schemeOverStackMap_left r) (cmp p₁ f) (cmp p₂ g)
  obtain ⟨e,_,_,⟨cell⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv ρH eqvH
  let evH := cmp e test
  have heH : ∀ z, (test.left.app ⟨op S₀⟩).toFunctor.obj z =
      (evH.left.app ⟨op S₀⟩).toFunctor.obj ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z) := by
    have he : ρH.left.vcomp (e.left.vcomp test.left) = test.left :=
      hom_schemeStack_eq_of_iso
        ((Bicategory.associator (B := SchPseudofunctor.{0}) ρH.left e.left test.left).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell test.left ≪≫
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) test.left)
    intro z
    exact congrArg (fun u : StackInGroupoids.Hom P.X (schemeStack T.left) =>
      (u.app ⟨op S₀⟩).toFunctor.obj z) he.symm
  refine ⟨T₀,l,r,test,evH,ts,sq,heH,?_,pts,?_⟩
  · intro z
    rw [← heH]
    exact pts _ z
  exact bigJFixed_product_caps L₀ R₀ D E hL hR hT x (schemeOverStackMap_left l) y
    (schemeOverStackMap_left r) prod hX hC hP p₁ p₂ xy f (properDMStack_hom_isProper hX hL prX f)
    g (properDMStack_hom_isProper hC hR prC g) test (properDMStack_hom_isProper hP hT prP test)
    c₁ c₂ coeff prP H hH prH πH hcH hdH ρH hρH evH heH
    prX K hK prK πK hcK hdK ρK hρK evK heK prC D' hD prD πD hcD hdD ρD hρD evD heD

/-- Product evaluation with both projections and a new evaluation on the
product slice, ready for the next exterior multiplication. -/
theorem bigJFixed_product_cut (L₀ R₀ : SmoothProjectiveComplexVariety)
    (D E : ℕ) [SmoothOfRelativeDimension D L₀.over.hom] [SmoothOfRelativeDimension E R₀.over.hom] :
    let L := L₀.over
    let R := R₀.over
    ∀ {X C P : StackOver S₀} (hX : IsSeparatedDMFiniteType X)
      (hC : IsSeparatedDMFiniteType C) (hP : IsSeparatedDMFiniteType P)
      (p₁ : StackOver.Hom P X) (p₂ : StackOver.Hom P C)
      (xy : IsTwoCartesian p₁.left p₂.left X.toBase C.toBase)
      (f : StackOver.Hom X (schemeOverStack L)) (g : StackOver.Hom C (schemeOverStack R))
      (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
      (_ : dmFiniteTypeProperStacks.IsProperStack P)
      (H : FppfSliceStack S₀) (hH : IsSeparatedDMFiniteType (Base(H)))
      (prH : dmFiniteTypeProperStacks.IsProperStack (Base(H)))
      {MH : Over (AlgSpace.ofScheme.obj S₀)} (πH : StackOver.Hom (Base(H)) (StackOver.ofAlgSpace MH))
      (hcH : coarseModuliSpaceDMStack (Base(H)) hH.1 hH.2.1 hH.2.2 MH.left πH.left)
      {dH : _} (hdH : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) H H
        (trivialCoherentAction (yonedaGrp.obj Tgrp) H.val) (𝟙 _) dH)
      (ρH : StackOver.Hom P (Base(H))) (hρH : IsProperMorphismDMStacks hP hH ρH)
      (_ : ρH.left.IsFiberwiseEquiv)
      (_ : dmFiniteTypeProperStacks.IsProperStack X)
      (K : FppfSliceStack S₀) (hK : IsSeparatedDMFiniteType (Base(K)))
      (prK : dmFiniteTypeProperStacks.IsProperStack (Base(K)))
      {MK : Over (AlgSpace.ofScheme.obj S₀)} (πK : StackOver.Hom (Base(K)) (StackOver.ofAlgSpace MK))
      (hcK : coarseModuliSpaceDMStack (Base(K)) hK.1 hK.2.1 hK.2.2 MK.left πK.left)
      {dK : _} (hdK : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) K K
        (trivialCoherentAction (yonedaGrp.obj Tgrp) K.val) (𝟙 _) dK)
      (ρK : StackOver.Hom X (Base(K))) (hρK : IsProperMorphismDMStacks hX hK ρK)
      (evK : StackOver.Hom (Base(K)) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj L)))
      (_ : ∀ x, (f.left.app ⟨op S₀⟩).toFunctor.obj x =
        (evK.left.app ⟨op S₀⟩).toFunctor.obj ((ρK.left.app ⟨op S₀⟩).toFunctor.obj x))
      (_ : dmFiniteTypeProperStacks.IsProperStack C)
      (D' : FppfSliceStack S₀) (hD : IsSeparatedDMFiniteType (Base(D')))
      (prD : dmFiniteTypeProperStacks.IsProperStack (Base(D')))
      {MD : Over (AlgSpace.ofScheme.obj S₀)} (πD : StackOver.Hom (Base(D')) (StackOver.ofAlgSpace MD))
      (hcD : coarseModuliSpaceDMStack (Base(D')) hD.1 hD.2.1 hD.2.2 MD.left πD.left)
      {dD : _} (hdD : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) D' D'
        (trivialCoherentAction (yonedaGrp.obj Tgrp) D'.val) (𝟙 _) dD)
      (ρD : StackOver.Hom C (Base(D'))) (hρD : IsProperMorphismDMStacks hC hD ρD)
      (evD : StackOver.Hom (Base(D')) (StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj R)))
      (_ : ∀ x, (g.left.app ⟨op S₀⟩).toFunctor.obj x =
        (evD.left.app ⟨op S₀⟩).toFunctor.obj ((ρD.left.app ⟨op S₀⟩).toFunctor.obj x)),
    ∃ (T₀ : SmoothProjectiveComplexVariety) (l : T₀.over ⟶ L) (r : T₀.over ⟶ R)
      (test : StackOver.Hom P (schemeOverStack T₀.over))
      (evH : StackOver.Hom (Base(H)) (schemeOverStack T₀.over)),
      SmoothOfRelativeDimension (D+E) T₀.over.hom ∧ IsPullback l.left r.left L.hom R.hom ∧
      (∀ z, (test.left.app ⟨op S₀⟩).toFunctor.obj z =
        (evH.left.app ⟨op S₀⟩).toFunctor.obj ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z)) ∧
      (∀ z, let t := ((evH.left.app ⟨op S₀⟩).toFunctor.obj
          ((ρH.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as
        t ≫ l.left = ((f.left.app ⟨op S₀⟩).toFunctor.obj ((p₁.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as ∧
        t ≫ r.left = ((g.left.app ⟨op S₀⟩).toFunctor.obj ((p₂.left.app ⟨op S₀⟩).toFunctor.obj z)).down.as) ∧
    let T := T₀.over
    let pull := fun {X X' : Over S₀} (p : X ⟶ X') =>
      show OrdinaryCohomologyRing (ComplexPoint X') ℂ →ₐ[ℂ] OrdinaryCohomologyRing (ComplexPoint X) ℂ from
        ordinaryCohomologyPullback ℂ (complexAnalytification.map p).hom
    let cmpH := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap T (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id T)
    let rH := cmpH.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hH πH hcH evH).val).hom
    let cmpK := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap L (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id L)
    let rK := cmpK.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hK πK hcK evK).val).hom
    let cmpD := IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap R (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id R)
    let rD := cmpD.symm.toContinuousMap.comp
      (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hD πD hcD evD).val).hom
    let f₀ := p₁
    let g₀ := p₂
    let ZH := trivialEquivariantDMStack H hH 1
    let ZK := trivialEquivariantDMStack K hK 1
    let ZD := trivialEquivariantDMStack D' hD 1
    let IX := Σ i, rationalChowGroup X.X i
    let JC := Σ j, rationalChowGroup C.X j
    let left := fun i : IX => localizedHomogeneousChowClass ZK i.1
      (trivialEquivariantChowLift 1 K hK hdK i.1 (chowProperPushforward ℂ i.1 hX hK ρK hρK i.2))
    let right := fun j : JC => localizedHomogeneousChowClass ZD j.1
      (trivialEquivariantChowLift 1 D' hD hdD j.1 (chowProperPushforward ℂ j.1 hC hD ρD hρD j.2))
    let matchLift := fun (i : IX) (j : JC) => localizedHomogeneousChowClass ZH (i.1+j.1)
      (trivialEquivariantChowLift 1 H hH hdH _ (chowProperPushforward ℂ _ hP hH ρH hρH
        ((bigJFixed_chow_product hX hC hP p₁ p₂ xy i.1 j.1).exists.choose i.2 j.2)))
    ∃ (U : Subalgebra Λ (Cap(ZH) × Cap(ZK))) (V : Subalgebra Λ (Cap(ZH) × Cap(ZD))),
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(K)).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback f₀.left
            (stackFiniteLocallyFree_pullback ρK.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZK (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp K dK hdK).left G) k) ∈ U) ∧
      (∀ (E : StackFiniteLocallyFreeModule (Base(H)).X) (G : StackFiniteLocallyFreeModule (Base(D')).X)
        (n : ℕ), (∀ o t, (E.pullback o).rank t = n) → (∀ o t, (G.pullback o).rank t = n) →
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ρH.left E) ≅
          stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g₀.left
            (stackFiniteLocallyFree_pullback ρD.left G))) → ∀ k : ℕ,
        (localizedEquivariantChernCap ZH (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp H dH hdH).left E) k,
         localizedEquivariantChernCap ZD (stackFiniteLocallyFree_pullback
            (trivialActionQuotientProjection Tgrp D' dD hdD).left G) k) ∈ V) ∧
      ∀ (A : Polynomial (CohomologyRing L₀)) (B : Polynomial (CohomologyRing R₀)),
      let tH := (A.map (pull l).toRingHom * B.map (pull r).toRingHom).map
        (ordinaryCohomologyPullback ℂ rH).toRingHom
      let tK := A.map (ordinaryCohomologyPullback ℂ rK).toRingHom
      let tD := B.map (ordinaryCohomologyPullback ℂ rD).toRingHom
      ∀ α ∈ U, ∀ β ∈ V, ∀ i j,
        bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MH)
          (localizedTrivialActionBettiCycleClass 1 H hH prH πH hcH coeff
            (α.1 (β.1 (matchLift i j)))) tH =
          bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MK)
            (localizedTrivialActionBettiCycleClass 1 K hK prK πK hcK coeff (α.2 (left i))) tK *
           bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj MD)
            (localizedTrivialActionBettiCycleClass 1 D' hD prD πD hcD coeff (β.2 (right j))) tD := by
  intro L R X C P hX hC hP p₁ p₂ xy f g coeff
    prP H hH prH MH πH hcH dH hdH ρH hρH eqvH
    prX K hK prK MK πK hcK dK hdK ρK hρK evK heK
    prC D' hD prD MD πD hcD dD hdD ρD hρD evD heD
  obtain ⟨T₀,l,r,test,evH,ts,sq,heH,pts,_,rest⟩ :=
    bigJFixed_product_cut_all L₀ R₀ D E hX hC hP p₁ p₂ xy f g coeff
      prP H hH prH πH hcH hdH ρH hρH eqvH prX K hK prK πK hcK hdK ρK hρK evK heK
      prC D' hD prD πD hcD hdD ρD hρD evD heD
  exact ⟨T₀,l,r,test,evH,ts,sq,heH,pts,rest⟩
end HodgeAtoms
