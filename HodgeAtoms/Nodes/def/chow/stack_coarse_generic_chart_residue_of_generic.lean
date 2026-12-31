module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.Spaces.Decent.ResidualSpaceExistence
import StacksFrontier.AlgebraicGeometry.Flatness.Devissage.Complete.AlgebraExistence
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The residue-field compatibility of a coarse chart factorisation: for
`φ` factoring the coarse image of the atlas restriction on an open
neighbourhood of `u`, with `φ u'` the generic point of `V`, the residue map
of `φ` at `u'` agrees, via the canonical identification `β : K ≃ κ(φ u')`,
with the map induced by the given generic factorization `g` of the
residue-field object `x`. Both sides are determined by the same map from
`K` to `κ(u')`, since `V → M` is a monomorphism and residue-field maps are
functorial. This is step 3 of `exists_etaleCoarseChartMap_of_generic`. -/
@[blueprint "stack_coarse_generic_chart_residue_of_generic"]
theorem coarseGenericChartResidue_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let K := V.functionField
    let i := (ClosedSubstack.inclusionOver X W.W).left
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (x : W.W.toStack.toSchPseudofunctor.obj
        (.mk (op (Spec (U.residueField u)))))
      (_ : Nonempty (x ≅
        (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj w))
      (hx : ∀ s : Spec (U.residueField u),
        StackPoints.ofObj ((i.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) s = ξ)
      (g : Spec (U.residueField u) ⟶ Spec K),
      c.2.2.2.1.app (op (Spec (U.residueField u)))
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) →
      ∀ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U') (φ : U' ⟶ V),
        ∀ (hju : j u' = u) (hφu' : φ u' = genericPoint V),
        c.2.2.2.1.app (op U') φ = pt c.1.left.obj
          ((c.2.1.left.app (.mk (op U'))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)) →
        ∃ β : ↥K ≃+* ↥(V.residueField (φ u')),
          ∀ a : ↥(V.residueField (φ u')),
            (φ.residueFieldMap u').hom a =
              (j.residueFieldMap u').hom
                ((U.residueFieldCongr hju).inv
                  ((Scheme.ΓSpecIso (U.residueField u)).hom
                    (g.appTop ((Scheme.ΓSpecIso K).inv (β.symm a))))) := by
  classical
  dsimp only
  intro x hxiso hx g hg U' j u' φ hju hφu' hφ
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let K := V.functionField
  let i := (ClosedSubstack.inclusionOver X W.W).left
  let w := (t.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  obtain ⟨eiso⟩ := hxiso
  let β0 : ↥K ≃+* ↥(V.residueField (genericPoint V)) :=
    Stacks.AlgebraicGeometry.genericResidueEquiv V
  let β : ↥K ≃+* ↥(V.residueField (φ u')) :=
    β0.trans (V.residueFieldCongr hφu').symm.commRingCatIsoToRingEquiv
  have he : (@IsOpenImmersion).presheaf c.2.2.2.1 :=
    c.2.2.2.2.2.2.2.2.2.1
  haveI : Mono c.2.2.2.1 :=
    MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone (fun _ _ f hf => by
        have : IsOpenImmersion f := hf
        exact inferInstance) _ he)
  obtain ⟨βp, hβp⟩ := Pseudofunctor.exists_eq_ofPresheafMap (t.vcomp c.2.1.left)
  have hkey : ∀ {S : Scheme.{u}} (f : S ⟶ U),
      βp.app (op S) f = pt c.1.left.obj
        ((c.2.1.left.app (.mk (op S))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) := by
    intro S f
    have hz : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩) =
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj U) f.op.toLoc _).trans (Category.comp_id f)
    have hiso : ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) ≅
        ((t.app (.mk (op S))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩)) :=
      ((Cat.Hom.toNatIso (t.naturality f.op.toLoc)).app ⟨⟨𝟙 U⟩⟩).symm ≪≫
        (t.app (.mk (op S))).toFunctor.mapIso (eqToIso hz)
    have hpt1 : pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((t.app (.mk (op S))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) :=
      hom_eq c.1.left.obj ((c.2.1.left.app (.mk (op S))).toFunctor.mapIso hiso).hom
    have hpt2 : pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((t.app (.mk (op S))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) =
        βp.app (op S) f := by
      have hm : Pseudofunctor.StrongTrans.Modification (t.vcomp c.2.1.left)
          (Pseudofunctor.ofPresheafMap βp) :=
        hβp.symm ▸ Pseudofunctor.StrongTrans.Modification.id _
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := c.1.left.obj)
        ((hm.app (.mk (op S))).toNatTrans.app
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))
      refine h.trans ?_
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj βp _
    exact (hpt1.trans hpt2).symm
  -- The residue-field schemes and canonical maps at `u'`.
  let α : Spec (U'.residueField u') ⟶ U' := U'.fromSpecResidueField u'
  let θhom : U.residueField u ⟶ U'.residueField u' :=
    (U.residueFieldCongr hju).inv ≫ j.residueFieldMap u'
  let θspec : Spec (U'.residueField u') ⟶ Spec (U.residueField u) := Spec.map θhom
  let δu : Spec (U.residueField u) ⟶ U := U.fromSpecResidueField u
  let δV : Spec K ⟶ V := V.fromSpecStalk (genericPoint V)
  have hinv_congr : ∀ {Y : Scheme.{u}} {y₁ y₂ : Y} (h : y₁ = y₂),
      Spec.map (Y.residueFieldCongr h).inv ≫ Y.fromSpecResidueField y₂ =
        Y.fromSpecResidueField y₁ := by
    intro Y y₁ y₂ h
    have hcc := Scheme.residueFieldCongr_fromSpecResidueField h
    calc Spec.map (Y.residueFieldCongr h).inv ≫ Y.fromSpecResidueField y₂
        = Spec.map (Y.residueFieldCongr h).inv ≫
            (Spec.map (Y.residueFieldCongr h).hom ≫ Y.fromSpecResidueField y₁) := by
          rw [hcc]
      _ = Y.fromSpecResidueField y₁ := by
          simp [← Category.assoc, ← Spec.map_comp]
  have hθδ : θspec ≫ δu = α ≫ j := by
    have h2 := Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField j u'
    calc θspec ≫ δu
        = Spec.map (j.residueFieldMap u') ≫
            (Spec.map (U.residueFieldCongr hju).inv ≫ δu) := by
          simp [θspec, θhom, Spec.map_comp, Category.assoc]
      _ = Spec.map (j.residueFieldMap u') ≫ U.fromSpecResidueField (j u') := by
          rw [hinv_congr hju]
      _ = α ≫ j := h2
  have hAB : α ≫ φ = θspec ≫ g ≫ δV := by
    apply (CategoryTheory.mono_iff_injective
      (c.2.2.2.1.app (op (Spec (U'.residueField u'))))).1 inferInstance
    have hleft : c.2.2.2.1.app (op (Spec (U'.residueField u'))) (α ≫ φ) =
        βp.app (op (Spec (U'.residueField u'))) (α ≫ j) := by
      calc c.2.2.2.1.app (op (Spec (U'.residueField u'))) (α ≫ φ)
          = c.1.left.obj.map α.op (c.2.2.2.1.app (op U') φ) := by
            simpa using c.2.2.2.1.naturality_apply α.op φ
        _ = c.1.left.obj.map α.op (βp.app (op U') j) := by
            rw [hφ, ← hkey j]
        _ = βp.app (op (Spec (U'.residueField u'))) (α ≫ j) := by
            simpa using (βp.naturality_apply α.op j).symm
    have hright : c.2.2.2.1.app (op (Spec (U'.residueField u')))
          (θspec ≫ g ≫ δV) =
        βp.app (op (Spec (U'.residueField u'))) (α ≫ j) := by
      calc c.2.2.2.1.app (op (Spec (U'.residueField u'))) (θspec ≫ g ≫ δV)
          = c.1.left.obj.map θspec.op
              (c.2.2.2.1.app (op (Spec (U.residueField u))) (g ≫ δV)) := by
            simpa using c.2.2.2.1.naturality_apply θspec.op
              (show Spec (U.residueField u) ⟶ V from g ≫ δV)
        _ = c.1.left.obj.map θspec.op (βp.app (op (Spec (U.residueField u))) δu) := by
            rw [hg, hom_eq c.1.left.obj
              ((c.2.1.left.app (.mk (op (Spec (U.residueField u))))).toFunctor.mapIso
                eiso).hom, ← hkey δu]
        _ = βp.app (op (Spec (U'.residueField u'))) (θspec ≫ δu) := by
            simpa using (βp.naturality_apply θspec.op δu).symm
        _ = βp.app (op (Spec (U'.residueField u'))) (α ≫ j) := by rw [hθδ]
    rw [hleft, hright]
  let gstar : K ⟶ U.residueField u :=
    (Scheme.ΓSpecIso K).inv ≫ g.appTop ≫ (Scheme.ΓSpecIso (U.residueField u)).hom
  let hom1' : V.residueField (genericPoint V) ⟶ U'.residueField u' :=
    (V.residueFieldCongr hφu').inv ≫ φ.residueFieldMap u'
  haveI : IsIso (V.residue (genericPoint V)) := Stacks.AlgebraicGeometry.isIso_residue_genericPoint V
  let hom2' : V.residueField (genericPoint V) ⟶ U'.residueField u' :=
    (asIso (V.residue (genericPoint V))).inv ≫ gstar ≫ θhom
  have hAfac : α ≫ φ =
      Spec.map hom1' ≫ V.fromSpecResidueField (genericPoint V) := by
    calc α ≫ φ = Spec.map (φ.residueFieldMap u') ≫
          V.fromSpecResidueField (φ u') :=
        (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ u').symm
      _ = Spec.map (φ.residueFieldMap u') ≫
            (Spec.map (V.residueFieldCongr hφu').inv ≫
              V.fromSpecResidueField (genericPoint V)) := by
          rw [hinv_congr hφu']
      _ = Spec.map hom1' ≫ V.fromSpecResidueField (genericPoint V) := by
          simp [hom1', Spec.map_comp, Category.assoc]
  have hgSpec : g = Spec.map gstar := by
    have h := Stacks.AlgebraicGeometry.specMap_comp_appTop_eq g
    have h' : Spec.map gstar = g := by
      calc Spec.map gstar = Spec.map (Scheme.ΓSpecIso (U.residueField u)).hom ≫
            Spec.map ((Scheme.ΓSpecIso K).inv ≫ g.appTop) := by
            simp [gstar, Spec.map_comp, Category.assoc]
        _ = Spec.map (Scheme.ΓSpecIso (U.residueField u)).hom ≫
            (Spec (U.residueField u)).isoSpec.inv ≫ g := by rw [h]
        _ = g := by
            rw [← Category.assoc, ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id,
              Category.id_comp]
    exact h'.symm
  have hδV : δV = Spec.map (asIso (V.residue (genericPoint V))).inv ≫
      V.fromSpecResidueField (genericPoint V) := by
    simp [δV, Scheme.fromSpecResidueField, ← Category.assoc, ← Spec.map_comp]
  have hBfac : θspec ≫ g ≫ δV =
      Spec.map hom2' ≫ V.fromSpecResidueField (genericPoint V) := by
    calc θspec ≫ g ≫ δV = Spec.map θhom ≫ Spec.map gstar ≫
          Spec.map (asIso (V.residue (genericPoint V))).inv ≫
            V.fromSpecResidueField (genericPoint V) := by
          rw [hgSpec, hδV]
      _ = Spec.map hom2' ≫ V.fromSpecResidueField (genericPoint V) := by
          simp [hom2', Spec.map_comp, Category.assoc]
  have hmonoRes : Mono (V.fromSpecResidueField (genericPoint V)) := by
    haveI : Unique ↥({genericPoint V} : Set V) :=
      ⟨⟨genericPoint V, rfl⟩, fun ⟨y, hy⟩ => Subtype.ext (Set.mem_singleton_iff.mp hy)⟩
    haveI := Stacks.AlgebraicGeometry.mono_sigmaDesc_fromSpecResidueField V ({genericPoint V} : Set V)
    haveI : IsIso (Limits.Sigma.ι (fun y : ↥({genericPoint V} : Set V) =>
        Spec (V.residueField y.val)) ⟨genericPoint V, rfl⟩) := by
      refine ⟨Limits.Sigma.desc fun j => eqToHom (congrArg
        (fun y : ↥({genericPoint V} : Set V) => Spec (V.residueField y.val))
        (Subsingleton.elim j ⟨genericPoint V, rfl⟩)), ?_, ?_⟩
      · simp
      · refine Limits.Sigma.hom_ext _ _ fun j => ?_
        obtain rfl : j = ⟨genericPoint V, rfl⟩ := Subsingleton.elim j _
        simp
    have hιd := Limits.Sigma.ι_comp_desc
      (fun y : ↥({genericPoint V} : Set V) => V.fromSpecResidueField y.val)
      ⟨genericPoint V, rfl⟩
    rw [← hιd]
    infer_instance
  have hspec : Spec.map hom1' = Spec.map hom2' := by
    haveI := hmonoRes
    refine (cancel_mono (V.fromSpecResidueField (genericPoint V))).1 ?_
    rw [← hAfac, ← hBfac]
    exact hAB
  have hhom : hom1' = hom2' := Spec.map_injective hspec
  refine ⟨β, fun a => ?_⟩
  obtain ⟨k, hk⟩ := β.surjective a
  subst hk
  have hε : ∀ z : ↥(V.residueField (genericPoint V)),
      (V.residueFieldCongr hφu').symm.commRingCatIsoToRingEquiv z =
        (V.residueFieldCongr hφu').inv.hom z := by
    intro z
    show (V.residueFieldCongr hφu').symm.commRingCatIsoToRingEquiv.toRingHom z = _
    rw [Stacks.AlgebraicGeometry.commRingCatIsoToRingEquiv_toRingHom, Iso.symm_hom]
  have hβk : β k =
      (V.residueFieldCongr hφu').inv.hom ((V.residue (genericPoint V)).hom k) := by
    have hβk0 : β k =
        (V.residueFieldCongr hφu').symm.commRingCatIsoToRingEquiv (β0 k) := by
      simp [β]
    rw [hβk0, hε]
    congr 1
  have key := ConcreteCategory.congr_hom hhom ((V.residue (genericPoint V)).hom k)
  simp only [RingEquiv.symm_apply_apply]
  simpa [hβk, hom1', hom2', θhom, gstar] using key

end HodgeAtoms.Stack
