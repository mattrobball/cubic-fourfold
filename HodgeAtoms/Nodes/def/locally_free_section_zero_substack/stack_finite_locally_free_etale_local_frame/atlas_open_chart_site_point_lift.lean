module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.def.stack_layer.points.map
import HodgeAtoms.Nodes.def.stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A surjective chart of the small étale site reaches every point of every object of
the site after a site refinement. -/
@[blueprint "atlas_open_chart_site_point_lift"]
theorem atlasOpenChart_site_point_lift {Y : StackInGroupoids.{u}}
    (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) A.v)
    (Q : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (x : Points Q.V.obj) :
    ∃ (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (f : Z ⟶ Q)
      (g : Z ⟶ A)
      (z : Points Z.V.obj),
      Points.map (EtaleSiteHom.φ f).hom z = x := by
  obtain ⟨UQ, aQ, haQ⟩ := Q.V.property.exists_etaleAtlas
  obtain ⟨uQ, huQ⟩ := etaleAtlas_points_surjective aQ haQ x
  let tQ : (schemeStack UQ).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
    (ofPresheafHom aQ).vcomp Q.v
  obtain ⟨Ret, hRet_et⟩ := A.isEtale.2.2 UQ tQ
  obtain ⟨Rsurj, hRsurj⟩ := hSurj.2.2 UQ tQ
  have hRet_surj : HoldsViaSome @Surjective Ret.toBase :=
    (representation_invariance (Or.inr (Or.inl rfl)) Rsurj Ret).1 hRsurj
  obtain ⟨πR, hgR_et⟩ := hRet_et
  have hgR_surj : Surjective (yoneda.preimage (πR.a ≫ Ret.toBase)) :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) Ret.isAlgebraicSpace
      Ret.toBase).1 hRet_surj πR
  let gR : πR.U ⟶ UQ := yoneda.preimage (πR.a ≫ Ret.toBase)
  have hgR_eq : yoneda.map gR = πR.a ≫ Ret.toBase := yoneda.map_preimage _
  obtain ⟨uR, huR⟩ := hgR_surj.surj uQ
  haveI : Etale gR := hgR_et
  haveI : Surjective gR := hgR_surj
  let projA : Ret.space ⟶ A.V.obj :=
    { app := fun b => TypeCat.ofHom fun r =>
        Pseudofunctor.ofPresheaf.objEquiv (P := A.V.obj) b
          ((Ret.equiv b).obj (show ULift.{u + 1} (Discrete (Ret.space.obj b)) from ⟨⟨r⟩⟩)).fst
      naturality := fun {b b'} w => by
        ext r
        exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := A.V.obj)
          ((Ret.naturality w).hom.app
            (show ULift.{u + 1} (Discrete (Ret.space.obj b)) from ⟨⟨r⟩⟩)).fst).trans
          (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := A.V.obj) w.toLoc _) }
  let φQ : yoneda.obj πR.U ⟶ Q.V.obj := yoneda.map gR ≫ aQ
  let φA : yoneda.obj πR.U ⟶ A.V.obj := πR.a ≫ projA
  let vZ : (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj πR.U)).toSchPseudofunctor.StrongTrans
      Y.toSchPseudofunctor := (ofPresheafHom φQ).vcomp Q.v
  have hvZ : IsRepresentableWith (HoldsViaSome @Etale) vZ :=
    compositionRepresentableEtale (ofPresheafHom φQ) Q.v
      (isRepresentableEtale_of_presheaf φQ (haQ.yoneda_map_comp gR).etale) Q.isEtale
  let Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    ⟨TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj πR.U, vZ, hvZ⟩
  have hsndpt : ∀ (b : Scheme.{u}ᵒᵖ) (z : (yoneda.obj πR.U).obj b),
      ((Ret.equiv b).obj (ULift.up (Discrete.mk (πR.a.app b z)))).snd.down.as =
        (yoneda.map gR).app b z := by
    intro b z
    have h := congrArg (fun f : yoneda.obj πR.U ⟶ yoneda.obj UQ => f.app b z) hgR_eq
    rw [h]
    rfl
  have hfstpt : ∀ (b : Scheme.{u}ᵒᵖ) (z : (yoneda.obj πR.U).obj b),
      ((Ret.equiv b).obj (ULift.up (Discrete.mk (πR.a.app b z)))).fst.down.as =
        φA.app b z := by
    intro b z
    rfl
  let L := (ofPresheafHom πR.a) ≫ Ret.bicategoricalEquivalence.hom
  have hφA : homOfStrongTrans (L ≫ TauCeti.Stack.twoFiberProduct.fst A.v tQ) = φA := by
    ext b z
    rfl
  have hφQ : homOfStrongTrans ((L ≫ TauCeti.Stack.twoFiberProduct.snd A.v tQ) ≫ (ofPresheafHom aQ)) = φQ := by
    ext b z
    exact congrArg (aQ.app b) (congrArg (fun f : yoneda.obj πR.U ⟶ yoneda.obj UQ => f.app b z) hgR_eq).symm
  have isoZ : @Iso ((ofAlgSpace Z.V).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) _ Z.v (((L ≫ TauCeti.Stack.twoFiberProduct.snd A.v tQ) ≫ (ofPresheafHom aQ)) ≫ Q.v) := by
    have h1 : (ofPresheafHom φQ) ≅ (L ≫ TauCeti.Stack.twoFiberProduct.snd A.v tQ) ≫ (ofPresheafHom aQ) := by
      rw [← hφQ]
      exact mapNatTransHomOfStrongTransIso _
    exact Bicategory.whiskerRightIso h1 Q.v
  have isoA1 : ((L ≫ TauCeti.Stack.twoFiberProduct.snd A.v tQ) ≫ (ofPresheafHom aQ)) ≫ Q.v ≅
      (L ≫ TauCeti.Stack.twoFiberProduct.fst A.v tQ) ≫ A.v :=
    (Bicategory.associator _ _ _).trans
      ((Bicategory.associator _ _ _).trans
        ((Bicategory.whiskerLeftIso _ (TauCeti.Stack.twoFiberProduct.iso A.v tQ).symm).trans
          (Bicategory.associator _ _ _).symm))
  have isoA2 : (L ≫ TauCeti.Stack.twoFiberProduct.fst A.v tQ) ≫ A.v ≅ (ofPresheafHom φA) ≫ A.v := by
    rw [← hφA]
    exact Bicategory.whiskerRightIso (mapNatTransHomOfStrongTransIso _).symm A.v
  have fA : Z ⟶ A := ⟨⟨φA⟩, isoZ.trans (isoA1.trans isoA2)⟩
  refine ⟨Z, ⟨⟨φQ⟩, Iso.refl _⟩, fA, schemePoint πR.U uR, ?_⟩
  have huR' : gR uR = uQ := huR
  have hpt : Points.map (yoneda.map gR) (schemePoint πR.U uR) = schemePoint UQ uQ := by
    subst huR'
    show Points.map (yoneda.map gR)
        (Points.mk ⟨Spec (πR.U.residueField uR),
          ⟨πR.U.residueField uR, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          πR.U.fromSpecResidueField uR⟩) =
      Points.mk ⟨Spec (UQ.residueField (gR uR)),
        ⟨UQ.residueField (gR uR), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        UQ.fromSpecResidueField (gR uR)⟩
    rw [Points.map_mk]
    apply Points.sound
    refine ⟨Spec (πR.U.residueField uR),
      ⟨πR.U.residueField uR, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (gR.residueFieldMap uR), ?_⟩
    show πR.U.fromSpecResidueField uR ≫ gR =
      Spec.map (gR.residueFieldMap uR) ≫ UQ.fromSpecResidueField (gR uR)
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField gR uR).symm
  show Points.map φQ (schemePoint πR.U uR) = x
  show Points.map (yoneda.map gR ≫ aQ) (schemePoint πR.U uR) = x
  rw [pointsMap_comp, hpt]
  exact huQ

end HodgeAtoms.Stack
