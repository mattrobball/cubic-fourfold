module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.extension_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.chart_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.nilpotent_unit_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

set_option backward.isDefEq.respectTransparency false in
theorem affineObstruction_extension_sheaf_map
    {U V : Scheme.{u}} [IsAffine V] (j : U ⟶ V) [IsClosedImmersion j]
    (hj : Function.Surjective j.base)
    {M : SheafOfModules.{u+1} (TauCeti.SheafOfModules.ringCatSheaf (Struct U))}
    (hM : M.IsQuasicoherent)
    {B : Sheaf (Jet U) CommRingCat.{u+1}} {φ : B ⟶ Struct U}
    (E : Stacks.Deformation.AlgebraExtension.{u+1,u+1,u+1} φ M)
    (d : Γ(V, ⊤) ≃+* E.extension.obj.obj (op (schemeEtaleObj U (𝟙 U))))
    (hd : ∀ x : Γ(V, ⊤), schemeEtaleRingEquiv U (𝟙 U) (j.appTop x) =
          (E.reduction.hom.app (op (schemeEtaleObj U (𝟙 U)))).hom (d x)) :
    let K := (ringedInverseImage (Morph j).geometric).obj (Struct V)
    ∃ t : K ⟶ E.extension, t ≫ E.reduction = (Morph j).structureMap ∧
      Function.Bijective (t.hom.app (op (schemeEtaleObj U (𝟙 U)))).hom := by
  intro K
  let F := schemeEtaleComparisonFunctor U ⋙ inducedFunctor
    (fun Q : SchemeChartEtaleObjectData (schemeStack U).toSchPseudofunctor => Q.object)
  let G := V.affineEtaleSource.ι ⋙ j.smallEtaleBaseChange ⋙ F
  let T := schemeEtaleObj U (𝟙 U)
  let hT := IsTerminal.op _ (schemeEtaleObjIdentityIsTerminal U)
  let W : V.AffineEtaleSource := ⟨Scheme.Etale.mk (𝟙 V), inferInstanceAs (IsAffine V)⟩
  let a : Scheme.Etale.mk (𝟙 U) ⟶ j.smallEtaleBaseChange.obj W.obj :=
    MorphismProperty.Over.homMk (pullback.lift j (𝟙 U) (by change j ≫ 𝟙 V = 𝟙 U ≫ j; simp)) (pullback.lift_snd _ _ _)
  have h₀ : IsPullback j (𝟙 U) (𝟙 V) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨r, hr, hn⟩ := thickening_chartRingEquiv_of_surjective j hj
  let e : Γ(V, ⊤) ≃+* K.obj.obj (op T) := r V U (𝟙 V) (𝟙 U) j h₀
  have he (x : Γ(V, ⊤)) : (Morph j).structureMap.hom.app (op T) (e x) =
      E.reduction.hom.app (op T) (d x) := (hr _ _ _ _ _ h₀ x).trans (hd x)
  have hs (Y : V.AffineEtaleSourceᵒᵖ) :
      Function.Surjective (E.reduction.hom.app (G.op.obj Y)).hom := by
    let P := Y.unop.obj
    have : IsAffine P.left := Y.unop.property
    have : IsAffine ((𝟭 Scheme).obj P.left) := Y.unop.property
    have hA : IsAffine (pullback P.hom j) := isAffine_of_isAffineHom (pullback.fst P.hom j)
    apply affineObstruction_chart_surjective (SchemeDM U) _ _ M hM E
    exact (isAffineEtaleObject_iff _).mpr ⟨_, hA, ⟨eqToIso
      (schemeEtaleComparisonFunctor_obj_V U (j.smallEtaleBaseChange.obj P))⟩⟩
  have hf (Y : V.AffineEtaleSourceᵒᵖ) :
      letI := ((K.obj.map (hT.to (G.op.obj Y))).hom.comp e.toRingHom).toAlgebra
      Algebra.FormallyEtale Γ(V, ⊤) (K.obj.obj (G.op.obj Y)) := by
    let P := Y.unop.obj
    have : IsAffine P.left := Y.unop.property
    have : IsAffine ((𝟭 Scheme).obj P.left) := Y.unop.property
    let b := pullback.fst P.hom j
    let c := pullback.snd P.hom j
    have hpb : IsPullback b c P.hom j := IsPullback.of_hasPullback _ _
    let eP : Γ(P.left, ⊤) ≃+* K.obj.obj (G.op.obj Y) := r _ _ P.hom c b hpb
    let _ : Algebra Γ(V, ⊤) Γ(P.left, ⊤) := P.hom.appTop.hom.toAlgebra
    have : IsAffine ((Functor.fromPUnit V).obj P.right) := inferInstanceAs (IsAffine V)
    have : Algebra.Etale Γ(V, ⊤) Γ(P.left, ⊤) :=
      RingHom.etale_algebraMap.mp (HasRingHomProperty.appTop (P := @Etale) P.hom inferInstance)
    let _ := ((K.obj.map (hT.to (G.op.obj Y))).hom.comp e.toRingHom).toAlgebra
    let f : P ⟶ Scheme.Etale.mk (𝟙 V) := MorphismProperty.Over.homMk P.hom (Category.comp_id P.hom)
    let g : Scheme.Etale.mk c ⟶ Scheme.Etale.mk (𝟙 U) := MorphismProperty.Over.homMk c (Category.comp_id c)
    have hto : hT.to (G.op.obj Y) = (F.map g).op := hT.hom_ext _ _
    apply Algebra.FormallyEtale.of_equiv (A := Γ(P.left, ⊤))
      (show Γ(P.left, ⊤) ≃ₐ[Γ(V, ⊤)] K.obj.obj (G.op.obj Y) from
        AlgEquiv.ofCommutes eP ?_)
    intro x
    change eP (P.hom.appTop x) = K.obj.map (hT.to (G.op.obj Y)) (e x)
    rw [hto]
    exact (hn _ _ _ _ _ hpb _ _ _ _ _ h₀ f g hpb.w x).symm
  let L : AsSmall.{0} V.AffineEtaleSourceᵒᵖ ⥤ V.AffineEtaleSourceᵒᵖ := AsSmall.down
  let H : V.AffineEtaleSourceᵒᵖ ⥤ AsSmall.{0} V.AffineEtaleSourceᵒᵖ := AsSmall.up
  have hbij (B : Sheaf (Jet U) CommRingCat.{u+1}) :
      Function.Bijective (fun f : K ⟶ B => (L ⋙ G.op).whiskerLeft f.hom) := by
    have hG := affineObstruction_extension_dense j hj K B
    constructor
    · intro f g heq
      apply hG.1
      exact congrArg (fun t => H.whiskerLeft t) heq
    · intro z
      obtain ⟨f, hf⟩ := hG.2 (H.whiskerLeft z)
      exact ⟨f, congrArg (fun t => L.whiskerLeft t) hf⟩
  obtain ⟨t, ht, ht'⟩ := affineObstruction_extension_sections E (L ⋙ G.op) hT
    (H.obj (op W)) (F.map a).op K (Morph j).structureMap e d he
    (fun Y => hf (L.obj Y)) (fun Y => hs (L.obj Y)) hbij
  refine ⟨t, ht, ?_⟩
  have hfun : ⇑(t.hom.app (op T)).hom = ⇑(e.symm.trans d) := by
    funext x
    obtain ⟨x, rfl⟩ := e.surjective x
    simpa using ht' x
  rw [hfun]
  exact (e.symm.trans d).bijective

end HodgeAtoms.Stack
