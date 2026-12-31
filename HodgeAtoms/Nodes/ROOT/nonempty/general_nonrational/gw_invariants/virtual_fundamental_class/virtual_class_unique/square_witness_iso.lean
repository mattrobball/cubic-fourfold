module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.unlift_lift_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open CategoryTheory.Pseudofunctor

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

universe u v w

/-- Given categories `C`, `D`, `E`, a full and faithful functor `L : D ⥤ E` and functors
`F G : C ⥤ D` with an isomorphism `F ⋙ L ≅ G ⋙ L`, this is the isomorphism `F ≅ G` obtained by
lifting the components of the given isomorphism through the fullness of `L`. -/
def natIso_of_comp_iso {C D E : Type*} [Category C] [Category D] [Category E]
    (L : D ⥤ E) [L.Full] [L.Faithful] {F G : C ⥤ D} (α : F ⋙ L ≅ G ⋙ L) : F ≅ G := by
  have hhom : ∀ x, L.map (L.preimage (α.hom.app x)) = α.hom.app x := fun x => L.map_preimage _
  have hinv : ∀ x, L.map (L.preimage (α.inv.app x)) = α.inv.app x := fun x => L.map_preimage _
  let app : ∀ x, F.obj x ≅ G.obj x := fun x =>
    { hom := L.preimage (α.hom.app x)
      inv := L.preimage (α.inv.app x)
      hom_inv_id := by
        apply L.map_injective
        rw [L.map_comp, hhom, hinv, L.map_id]
        exact congrArg (fun t : F ⋙ L ⟶ F ⋙ L => t.app x) α.hom_inv_id
      inv_hom_id := by
        apply L.map_injective
        rw [L.map_comp, hhom, hinv, L.map_id]
        exact congrArg (fun t : G ⋙ L ⟶ G ⋙ L => t.app x) α.inv_hom_id }
  refine NatIso.ofComponents app ?_
  intro x y f
  apply L.map_injective
  rw [L.map_comp, L.map_comp]
  rw [hhom y, hhom x]
  exact α.hom.naturality f

/-- If `L : G ⟶ H` is a strong transformation between pseudofunctors into `Cat` whose component
functors are full and faithful, then `η ≫ L ≅ θ ≫ L` implies `η ≅ θ`. -/
theorem strongTrans_iso_of_postcomp_iso
    {B : Type u} [Bicategory B]
    {F G H : B ⥤ᵖ Cat.{v, w}}
    (L : G ⟶ H)
    (hLfull : ∀ a, (L.app a).toFunctor.Full) (hLfaith : ∀ a, (L.app a).toFunctor.Faithful)
    (η θ : F ⟶ G) (e : η ≫ L ≅ θ ≫ L) : Nonempty (η ≅ θ) := by
  let hmk : ∀ a, η.app a ≅ θ.app a := by
    intro a
    haveI := hLfull a
    haveI := hLfaith a
    let fA : ((η ≫ L).app a).toFunctor ≅ ((θ ≫ L).app a).toFunctor :=
      { hom := (e.hom.as.app a).toNatTrans
        inv := (e.inv.as.app a).toNatTrans
        hom_inv_id := congrArg (fun t => Cat.Hom₂.toNatTrans (t.as.app a)) e.hom_inv_id
        inv_hom_id := congrArg (fun t => Cat.Hom₂.toNatTrans (t.as.app a)) e.inv_hom_id }
    have α : (η.app a).toFunctor ⋙ (L.app a).toFunctor ≅
        (θ.app a).toFunctor ⋙ (L.app a).toFunctor := fA
    exact Cat.Hom.isoMk (natIso_of_comp_iso (L.app a).toFunctor α)
  have hmap : ∀ (a : B) (Y : F.obj a),
      (L.app a).toFunctor.map ((hmk a).hom.toNatTrans.app Y) =
        (e.hom.as.app a).toNatTrans.app Y := by
    intro a Y
    haveI := hLfull a
    exact Functor.map_preimage (L.app a).toFunctor ((e.hom.as.app a).toNatTrans.app Y)
  refine ⟨StrongTrans.isoMk hmk ?_⟩
  intro a b f
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext X
  haveI := hLfaith b
  apply (L.app b).toFunctor.map_injective
  have hnat := congrArg (fun t : Cat.Hom₂ _ _ => t.toNatTrans.app X) (e.hom.as.naturality f)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app] at hnat
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Functor.map_comp]
  rw [hmap b ((F.map f).toFunctor.obj X)]
  rw [StrongTrans.comp_naturality_hom_app, StrongTrans.comp_naturality_hom_app] at hnat
  have hΩ := ((L.naturality f).hom.toNatTrans).naturality ((hmk a).hom.toNatTrans.app X)
  have hΩ2 : (L.app b).toFunctor.map ((G.map f).toFunctor.map ((hmk a).hom.toNatTrans.app X)) ≫
      (L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X) =
      (L.naturality f).hom.toNatTrans.app ((η.app a).toFunctor.obj X) ≫
        (H.map f).toFunctor.map ((e.hom.as.app a).toNatTrans.app X) := by
    have h := hΩ
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, hmap a X] at h
    exact h
  have hiso : IsIso ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X)) :=
    ⟨(L.naturality f).inv.toNatTrans.app ((θ.app a).toFunctor.obj X),
      Cat.Hom.hom_inv_id_toNatTrans_app (L.naturality f) _,
      Cat.Hom.inv_hom_id_toNatTrans_app (L.naturality f) _⟩
  haveI : IsIso ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X)) := hiso
  apply (cancel_mono ((L.naturality f).hom.toNatTrans.app ((θ.app a).toFunctor.obj X))).mp
  simp only [Category.assoc] at hnat ⊢
  rw [hΩ2]
  exact hnat

/-- Every component functor of the comparison strong transformation
`markedCurveStackLiftToFamilies n S` from the lifted marked-curve stack to the marked-curve
families is full. -/
theorem markedCurveStackLiftToFamilies_full (n : ℕ) (S : Scheme.{0}) :
    ∀ t, ((markedCurveStackLiftToFamilies n S).app t).toFunctor.Full := by
  intro t
  dsimp only [markedCurveStackLiftToFamilies, markedCurveStackLiftToFamiliesApp,
    Functor.toCatHom_toFunctor]
  have : (ULiftHom.down (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ULiftHom.equiv (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  have : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ShrinkHoms.equivalence ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  exact Functor.Full.comp _ _

/-- Every component functor of the comparison strong transformation
`markedCurveStackLiftToFamilies n S` from the lifted marked-curve stack to the marked-curve
families is faithful. -/
theorem markedCurveStackLiftToFamilies_faithful (n : ℕ) (S : Scheme.{0}) :
    ∀ t, ((markedCurveStackLiftToFamilies n S).app t).toFunctor.Faithful := by
  intro t
  dsimp only [markedCurveStackLiftToFamilies, markedCurveStackLiftToFamiliesApp,
    Functor.toCatHom_toFunctor]
  have : (ULiftHom.down (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ULiftHom.equiv (C := (markedCurveStack.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  have : (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).IsEquivalence :=
    (ShrinkHoms.equivalence ((markedCurveFamilies.{0} n).obj
      ((Over.forget S).op.toPseudofunctor.obj t))).isEquivalence_inverse
  exact Functor.Faithful.comp _ _

/-- Two morphisms `p₀, p₀'` from the degree-β stable-map slice pseudofunctor to the stack of
prestable curves are isomorphic as soon as each gives an isomorphism of the lifted map followed
by `markedCurveStackLiftToFamilies` with the degree forgetful morphism. -/
theorem nonempty_iso_p0_of_mp
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)} :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ {p₀ p₀' : (degreeStableMapProperty Y n β).fullsubcategory ⟶
        prestableCurveStack n (Spec (.of ℂ))},
      (liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
        degreeForgetfulMorphism Y n β) →
      (liftStrongTrans.{1} p₀' ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
        degreeForgetfulMorphism Y n β) →
      Nonempty (p₀ ≅ p₀') := by
  intro p₀ p₀' mp mp'
  have hfull : ∀ t, ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app t).toFunctor.Full :=
    markedCurveStackLiftToFamilies_full n _
  have hfaith : ∀ t, ((markedCurveStackLiftToFamilies n (Spec (.of ℂ))).app t).toFunctor.Faithful :=
    markedCurveStackLiftToFamilies_faithful n _
  obtain ⟨e'⟩ := strongTrans_iso_of_postcomp_iso
    (L := markedCurveStackLiftToFamilies n (Spec (.of ℂ))) hfull hfaith
    (liftStrongTrans.{1} p₀) (liftStrongTrans.{1} p₀') (mp ≪≫ mp'.symm)
  have h1 : unliftStrongTrans.{1} (liftStrongTrans.{1} p₀) ≅
      unliftStrongTrans.{1} (liftStrongTrans.{1} p₀') := unliftStrongTransIso e'
  obtain ⟨i1⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso p₀
  obtain ⟨i2⟩ := nonempty_unliftStrongTrans_liftStrongTrans_iso p₀'
  exact ⟨i1.symm ≪≫ h1 ≪≫ i2⟩

/-- Two properties `P` and `Q` of comparison maps realized by stable-map universal squares have
their realizing maps isomorphic: the maps `p, p' : M → B` and `q, q' : C → B` extracted from any
two realizations with properties `P` and `Q` are pairwise isomorphic. -/
theorem stableMapUniversalSquareWith_witness_iso
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {P Q : ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B → StackInGroupoids.Hom C B → Prop}
    (hP : stableMapUniversalSquareWith Y n β (some P))
    (hQ : stableMapUniversalSquareWith Y n β (some Q)) :
    ∃ (B C : StackInGroupoids.{0})
      (p p' : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
      (q q' : StackInGroupoids.Hom C B),
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (stableMapDMRealization Y n β).X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p p') ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := C.toSchPseudofunctor) (G := B.toSchPseudofunctor)) q q') := by
  rw [stableMapUniversalSquareWith_eq] at hP hQ
  obtain ⟨p₀, mp, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
    hiM, hiB, hiC, hDM, hB, hC, hFaith, hRepP, hRepQ, hFamily, hComp, hPprop⟩ := hP
  obtain ⟨p₀', mp', hBG', hBS', hCG', hCS', iM', iB', iC', p', q', bCurve', ib', ip', iq',
    hiM', hiB', hiC', hDM', hB', hC', hFaith', hRepP', hRepQ', hFamily', hComp', hQprop⟩ := hQ
  have eM : iM ≅ iM' := isoOfIsSliceInclusion hiM hiM'
  have eB : iB ≅ iB' := isoOfIsSliceInclusion hiB hiB'
  have eC : iC ≅ iC' := isoOfIsSliceInclusion hiC hiC'
  obtain ⟨ep0⟩ := nonempty_iso_p0_of_mp (Y := Y) (n := n) (β := β) mp mp'
  have e1 : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅
      iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p' :=
    ip ≪≫ Bicategory.whiskerRightIso ep0 iB ≪≫ Bicategory.whiskerLeftIso p₀' eB ≪≫
      ip'.symm ≪≫ Bicategory.whiskerRightIso eM.symm
        ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p')
  have ep : p ≅ p' := strongTransIsoOfSliceRestriction hiM e1
  have h2 : ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB ≅
      ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB' :=
    Bicategory.whiskerLeftIso _ eB
  have h12 := iq ≪≫ h2
  have h3 := h12 ≪≫ iq'.symm
  have h4 := h3 ≪≫ Bicategory.whiskerRightIso eC.symm
    ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q')
  have eq : q ≅ q' := strongTransIsoOfSliceRestriction hiC h4
  exact ⟨(StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X,
    (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X,
    p, p', q, q', ⟨ep⟩, ⟨eq⟩⟩

end HodgeAtoms.Stack
