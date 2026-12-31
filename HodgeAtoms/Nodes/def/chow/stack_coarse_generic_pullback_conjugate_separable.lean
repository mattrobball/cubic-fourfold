module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec
import StacksFrontier.AlgebraicGeometry.SeminormalizationGluing.Basic
import StacksFrontier.RingTheory.DiscreteValuationRing.EppUniverseDescent

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- For `K`-embeddings `τ, σ` of the finite residue extension into an algebraic closure,
`σ a` is separable over the copy of the residue field given by `τ`. The atlas pulled
back along `Spec κ(q) ⟶ W` is étale over `Spec κ(q)` by `hEtale`, so a scheme chart of
that algebraic space has separable residue extensions, and `σ` factors through one of
them because `τ` and `σ` determine the same geometric point of the coarse space. -/
@[blueprint "stack_coarse_generic_pullback_conjugate_separable"]
theorem coarseGenericPullback_conjugate_separable
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ (q : Q) (hqψ : ψ q = genericPoint V),
        letI : Algebra ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
          ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
        ∀ (τ σ : ↥(Q.residueField q) →ₐ[↥(V.residueField (genericPoint V))]
            AlgebraicClosure ↥(V.residueField (genericPoint V)))
          (a : ↥(Q.residueField q)),
          @IsSeparable (Q.residueField q)
            (AlgebraicClosure ↥(V.residueField (genericPoint V))) _ _ τ.toAlgebra (σ a) := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ τ σ a
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let L := Q.residueField q
  letI : Algebra ↥(V.residueField (genericPoint V)) ↥L :=
    ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
  let ι : Spec L ⟶ Q := Q.fromSpecResidueField q
  let tL : StackInGroupoids.Hom (schemeStack (Spec L)) W.W.toStack :=
    (schemeStackMap (ι ≫ aQ)).vcomp t
  obtain ⟨_, _, hR⟩ := (isRepresentableWith_iff t).mp hEtale
  obtain ⟨R, hToBase⟩ := hR (Spec L) tL
  obtain ⟨π, hEtπ⟩ := hToBase
  let f : π.U ⟶ Spec L := yoneda.preimage (π.a ≫ R.toBase)
  haveI : Etale f := hEtπ
  let K := ↥(V.residueField (genericPoint V))
  let Ω := AlgebraicClosure K
  haveI : IsAlgClosed Ω := inferInstance
  let SΩ := Spec (CommRingCat.of Ω)
  let eτ : SΩ ⟶ Spec L := Spec.map (CommRingCat.ofHom τ.toRingHom)
  let eσ : SΩ ⟶ Spec L := Spec.map (CommRingCat.ofHom σ.toRingHom)
  let φσ : SΩ ⟶ U := eσ ≫ ι ≫ aQ
  let xσ := (t.app ⟨op SΩ⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (SΩ ⟶ U)) from ⟨⟨φσ⟩⟩)
  let xτ := (tL.app ⟨op SΩ⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (SΩ ⟶ Spec L)) from ⟨⟨eτ⟩⟩)
  let M := c.1.left
  let πW := c.2.1.left
  have hCoarse := c.2.2.2.2.2.2.2.1
  let j : yoneda.obj V ⟶ M.obj := c.2.2.2.1
  let α : yoneda.obj U ⟶ M.obj := homOfStrongTrans (t.vcomp πW)
  have hw : yoneda.map ψ ≫ j = yoneda.map aQ ≫ α := hpb.w
  have happ {P Q R : SchPseudofunctor.{u}} (η : P.StrongTrans Q) (θ : Q.StrongTrans R) (b) :
      (η.vcomp θ).app b = η.app b ≫ θ.app b := rfl
  have hV (ρ : ↥L →ₐ[K] Ω) :
      (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Q.fromSpecResidueField q) ≫ ψ =
        Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
          V.fromSpecResidueField (genericPoint V) := by
    have hresR : (ψ.residueFieldMap q).hom =
        (((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom)).comp
          (V.residueFieldCongr hqψ).hom.hom := by
      simp only [RingHom.comp_assoc, ← CommRingCat.hom_comp, ← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, CommRingCat.hom_id, RingHom.comp_id]
    have hcat : ψ.residueFieldMap q ≫ CommRingCat.ofHom ρ.toRingHom =
        (V.residueFieldCongr hqψ).hom ≫ CommRingCat.ofHom (algebraMap K Ω) := by
      apply CommRingCat.hom_ext
      ext k
      show ρ.toRingHom ((ψ.residueFieldMap q).hom k) =
        algebraMap K Ω ((V.residueFieldCongr hqψ).hom.hom k)
      rw [hresR]
      exact ρ.commutes _
    calc (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Q.fromSpecResidueField q) ≫ ψ
        = Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫
            (Spec.map (ψ.residueFieldMap q) ≫ V.fromSpecResidueField (ψ q)) := by
          rw [Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
      _ = Spec.map (ψ.residueFieldMap q ≫ CommRingCat.ofHom ρ.toRingHom) ≫
            V.fromSpecResidueField (ψ q) := by
          simp only [← Category.assoc, ← Spec.map_comp]
          rfl
      _ = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
            (Spec.map (V.residueFieldCongr hqψ).hom ≫ V.fromSpecResidueField (ψ q)) := by
          rw [hcat]
          exact (congrArg (· ≫ V.fromSpecResidueField (ψ q))
            (AlgebraicGeometry.Spec.map_comp _ _)).trans (Category.assoc _ _ _)
      _ = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
            V.fromSpecResidueField (genericPoint V) := by
          rw [Scheme.residueFieldCongr_fromSpecResidueField]
  have hpre :
      homOfStrongTrans ((schemeStackMap (ι ≫ aQ)).vcomp (t.vcomp πW)) =
        yoneda.map (ι ≫ aQ) ≫ α := by
    have hSSM {b : Scheme.{u}ᵒᵖ} (x : b.unop ⟶ Spec L) :
        ((schemeStackMap (ι ≫ aQ)).app ⟨b⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (b.unop ⟶ Spec L)) from ⟨⟨x⟩⟩) =
          (show ULift.{u + 1} (Discrete (b.unop ⟶ U)) from ⟨⟨x ≫ (ι ≫ aQ)⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective
      rw [HodgeAtoms.schemeStackMap_def]
      exact CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map (ι ≫ aQ)) _
    ext b x
    calc ((homOfStrongTrans ((schemeStackMap (ι ≫ aQ)).vcomp (t.vcomp πW))).app b) x
        = Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) b
            ((((schemeStackMap (ι ≫ aQ)).vcomp (t.vcomp πW)).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ Spec L)) from ⟨⟨x⟩⟩)) :=
          homOfStrongTrans_app _ _ _
      _ = Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) b
            (((t.vcomp πW).app ⟨b⟩).toFunctor.obj
              (((schemeStackMap (ι ≫ aQ)).app ⟨b⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (b.unop ⟶ Spec L)) from ⟨⟨x⟩⟩))) := by
          congr 1
      _ = Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) b
            (((t.vcomp πW).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ U)) from ⟨⟨x ≫ (ι ≫ aQ)⟩⟩)) :=
          congrArg _ (congrArg _ (hSSM x))
      _ = α.app b (x ≫ (ι ≫ aQ)) :=
          (homOfStrongTrans_app _ _ _).symm
      _ = ((yoneda.map (ι ≫ aQ) ≫ α).app b) x := by
          simp
  have hα (ρ : ↥L →ₐ[K] Ω) :
      α.app (op SΩ)
          (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ ι ≫ aQ) =
        j.app (op SΩ) (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
          V.fromSpecResidueField (genericPoint V)) := by
    have hw' : j.app (op SΩ)
          ((Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ ι) ≫ ψ) =
        α.app (op SΩ) ((Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ ι) ≫ aQ) := by
      have h := CategoryTheory.types_congr_hom (NatTrans.congr_app hw (op SΩ))
        (Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ ι)
      simpa using h
    rw [← Category.assoc, ← hw']
    show j.app (op SΩ)
          ((Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ Q.fromSpecResidueField q) ≫ ψ) =
        j.app (op SΩ) (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫
          V.fromSpecResidueField (genericPoint V))
    rw [hV ρ]
  have hτobj : Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) (op SΩ)
        ((πW.app ⟨op SΩ⟩).toFunctor.obj xτ) =
      α.app (op SΩ) (eτ ≫ ι ≫ aQ) := by
    calc Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) (op SΩ)
          ((πW.app ⟨op SΩ⟩).toFunctor.obj xτ)
        = Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) (op SΩ)
            ((((schemeStackMap (ι ≫ aQ)).vcomp (t.vcomp πW)).app ⟨op SΩ⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (SΩ ⟶ Spec L)) from ⟨⟨eτ⟩⟩)) := by
          congr 1
      _ = (homOfStrongTrans ((schemeStackMap (ι ≫ aQ)).vcomp (t.vcomp πW))).app
            (op SΩ) eτ :=
          (homOfStrongTrans_app _ _ _).symm
      _ = α.app (op SΩ) (eτ ≫ ι ≫ aQ) := by
          rw [hpre]
          simp
  have hσobj : Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) (op SΩ)
        ((πW.app ⟨op SΩ⟩).toFunctor.obj xσ) =
      α.app (op SΩ) (eσ ≫ ι ≫ aQ) := by
    calc Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) (op SΩ)
          ((πW.app ⟨op SΩ⟩).toFunctor.obj xσ)
        = Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) (op SΩ)
            (((t.vcomp πW).app ⟨op SΩ⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (SΩ ⟶ U)) from ⟨⟨eσ ≫ ι ≫ aQ⟩⟩)) := by
          congr 1
      _ = (homOfStrongTrans (t.vcomp πW)).app (op SΩ) (eσ ≫ ι ≫ aQ) :=
          (homOfStrongTrans_app _ _ _).symm
      _ = α.app (op SΩ) (eσ ≫ ι ≫ aQ) := rfl
  have hpt : pt M.obj ((πW.app ⟨op SΩ⟩).toFunctor.obj xτ) =
      pt M.obj ((πW.app ⟨op SΩ⟩).toFunctor.obj xσ) := by
    apply congrArg (pt M.obj)
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := M.obj) (op SΩ)).injective
    rw [hτobj, hσobj]
    show α.app (op SΩ) (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ ι ≫ aQ) =
      α.app (op SΩ) (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ ι ≫ aQ)
    rw [hα τ, hα σ]
  have hiso : Nonempty (xτ ≅ xσ) :=
    IsGeometricPointBijection.nonempty_iso_obj hCoarse.2 Ω hpt
  obtain ⟨iso⟩ := hiso
  let cpb : Limits.CategoricalPullback (t.app ⟨op SΩ⟩).toFunctor (tL.app ⟨op SΩ⟩).toFunctor :=
    { fst := show ULift.{u + 1} (Discrete (SΩ ⟶ U)) from ⟨⟨φσ⟩⟩
      snd := show ULift.{u + 1} (Discrete (SΩ ⟶ Spec L)) from ⟨⟨eτ⟩⟩
      iso := iso.symm }
  let y : R.space.obj (op SΩ) := R.pointOf cpb
  obtain ⟨w, hw⟩ := HodgeAtoms.Stack.algebraicallyClosedEtalePresentationPoint Ω π y
  let gU : π.U ⟶ U := yoneda.preimage (π.a ≫ R.toSource)
  have hlift : yoneda.map w ≫ π.a = yonedaEquiv.symm y := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply]
    exact hw
  obtain ⟨δ⟩ : Nonempty (R.objOf (R.pointOf cpb) ≅ cpb) :=
    (R.pointOf_eq_iff).1 (R.pointOf_objOf (R.pointOf cpb))
  have hpt_fst : R.toSource.app (op SΩ) (R.pointOf cpb) = pt (yoneda.obj U) cpb.fst := by
    rw [R.toSource_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.fst
  have hpt_snd : R.toBase.app (op SΩ) (R.pointOf cpb) = pt (yoneda.obj (Spec L)) cpb.snd := by
    rw [R.toBase_app]
    exact Pseudofunctor.ofPresheaf.eq_of_hom δ.hom.snd
  have hwf : w ≫ f = eτ := by
    have hpt : yoneda.map (pt (yoneda.obj (Spec L)) cpb.snd) =
        yonedaEquiv.symm (R.pointOf cpb) ≫ R.toBase := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hpt_snd.symm
    have h : yoneda.map (w ≫ yoneda.preimage (π.a ≫ R.toBase)) =
        yoneda.map (𝟙 SΩ ≫ pt (yoneda.obj (Spec L)) cpb.snd) := by
      calc yoneda.map (w ≫ yoneda.preimage (π.a ≫ R.toBase))
          = yonedaEquiv.symm y ≫ R.toBase := by
            rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, hlift]
        _ = yoneda.map (𝟙 SΩ ≫ pt (yoneda.obj (Spec L)) cpb.snd) := by
            rw [← hpt]
            exact (congrArg yoneda.map (Category.id_comp _)).symm
    have hfin := yoneda.map_injective h
    show w ≫ yoneda.preimage (π.a ≫ R.toBase) = eτ
    rw [hfin]
    exact Category.id_comp _
  have hwg : w ≫ gU = φσ := by
    have hpt : yoneda.map (pt (yoneda.obj U) cpb.fst) =
        yonedaEquiv.symm (R.pointOf cpb) ≫ R.toSource := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_yoneda_map, yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hpt_fst.symm
    have h : yoneda.map (w ≫ yoneda.preimage (π.a ≫ R.toSource)) =
        yoneda.map (𝟙 SΩ ≫ pt (yoneda.obj U) cpb.fst) := by
      calc yoneda.map (w ≫ yoneda.preimage (π.a ≫ R.toSource))
          = yonedaEquiv.symm y ≫ R.toSource := by
            rw [Functor.map_comp, Functor.map_preimage, ← Category.assoc, hlift]
        _ = yoneda.map (𝟙 SΩ ≫ pt (yoneda.obj U) cpb.fst) := by
            rw [← hpt]
            exact (congrArg yoneda.map (Category.id_comp _)).symm
    have hfin := yoneda.map_injective h
    show w ≫ yoneda.preimage (π.a ≫ R.toSource) = φσ
    rw [hfin]
    exact Category.id_comp _
  have hj : (@IsOpenImmersion).presheaf j := c.2.2.2.2.2.2.2.2.2.1
  have haQopen : IsOpenImmersion aQ := hj.property α (yoneda.map ψ) aQ hpb
  haveI : IsIso (aQ.residueFieldMap q) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_of_isOpenImmersion aQ haQopen q
  have hι : ι (eτ (IsLocalRing.closedPoint Ω)) = q :=
    Scheme.fromSpecResidueField_apply q _
  have hfp : eτ (IsLocalRing.closedPoint Ω) = f (w (IsLocalRing.closedPoint Ω)) := by
    rw [← hwf]
    rfl
  have hg : gU (w (IsLocalRing.closedPoint Ω)) = aQ q := by
    have h1 : (w ≫ gU) (IsLocalRing.closedPoint Ω) = φσ (IsLocalRing.closedPoint Ω) := by
      rw [hwg]
    have h2 : φσ (IsLocalRing.closedPoint Ω) = aQ q :=
      congrArg aQ (Scheme.fromSpecResidueField_apply q (eσ (IsLocalRing.closedPoint Ω)))
    exact h1.trans h2
  have hfib : ∀ s : ↥(Spec L), Etale (f.fiberToSpecResidueField s) := by
    intro s
    change Etale (Limits.pullback.snd f ((Spec L).fromSpecResidueField s))
    infer_instance
  letI : Algebra ↥((Spec L).residueField (f (w (IsLocalRing.closedPoint Ω))))
      ↥(π.U.residueField (w (IsLocalRing.closedPoint Ω))) :=
    (f.residueFieldMap (w (IsLocalRing.closedPoint Ω))).hom.toAlgebra
  haveI hsepFE : Algebra.IsSeparable
      ↥((Spec L).residueField (f (w (IsLocalRing.closedPoint Ω))))
      ↥(π.U.residueField (w (IsLocalRing.closedPoint Ω))) :=
    Stacks.AlgebraicGeometry.isSeparable_residueField_of_etale_fibers f hfib _
  haveI : IsIso (ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω))) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField Q q _
  let eRcat : L ⟶ (Spec L).residueField (f (w (IsLocalRing.closedPoint Ω))) :=
    (Q.residueFieldCongr hι).inv ≫ ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω)) ≫
      ((Spec L).residueFieldCongr hfp).hom
  haveI : IsIso eRcat := by
    show IsIso ((Q.residueFieldCongr hι).inv ≫
      ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω)) ≫
      ((Spec L).residueFieldCongr hfp).hom)
    infer_instance
  let eR : ↥L ≃+* ↥((Spec L).residueField (f (w (IsLocalRing.closedPoint Ω)))) :=
    (CategoryTheory.asIso eRcat).commRingCatIsoToRingEquiv
  let Dwcat := (Scheme.SpecToEquivOfField Ω π.U w).snd
  let Dw : ↥(π.U.residueField (w (IsLocalRing.closedPoint Ω))) →+* Ω := Dwcat.hom
  have hτcat : eRcat ≫ (f.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat) =
      CommRingCat.ofHom τ.toRingHom := by
    let Dwf := (Scheme.SpecToEquivOfField Ω (Spec L) (w ≫ f)).snd
    let Dτ := (Scheme.SpecToEquivOfField Ω (Spec L) eτ).snd
    let Dτει := (Scheme.SpecToEquivOfField Ω Q (eτ ≫ ι)).snd
    have hcomp_f : f.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat = Dwf :=
      (Scheme.descResidueField_stalkClosedPointTo_comp f w).symm
    have heq_f : Dwf = ((Spec L).residueFieldCongr hfp.symm).hom ≫ Dτ := by
      have heq : Scheme.SpecToEquivOfField Ω (Spec L) (w ≫ f) =
          Scheme.SpecToEquivOfField Ω (Spec L) eτ := by rw [hwf]
      obtain ⟨e, he⟩ := (Scheme.SpecToEquivOfField_eq_iff).mp heq
      exact he
    have hcomp_ιτ : ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω)) ≫ Dτ = Dτει :=
      (Scheme.descResidueField_stalkClosedPointTo_comp ι eτ).symm
    have heq_ιτ : Dτει = (Q.residueFieldCongr hι).hom ≫ CommRingCat.ofHom τ.toRingHom := by
      have heq : Scheme.SpecToEquivOfField Ω Q (eτ ≫ ι) =
          ⟨q, CommRingCat.ofHom τ.toRingHom⟩ := by
        have h1 : eτ ≫ ι =
            (Scheme.SpecToEquivOfField Ω Q).invFun ⟨q, CommRingCat.ofHom τ.toRingHom⟩ := rfl
        rw [h1]
        exact (Scheme.SpecToEquivOfField Ω Q).right_inv _
      obtain ⟨e, he⟩ := (Scheme.SpecToEquivOfField_eq_iff).mp heq
      exact he
    calc eRcat ≫ (f.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat)
        = (Q.residueFieldCongr hι).inv ≫
            ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω)) ≫
            (((Spec L).residueFieldCongr hfp).hom ≫ Dwf) := by
          show ((Q.residueFieldCongr hι).inv ≫
            ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω)) ≫
            ((Spec L).residueFieldCongr hfp).hom) ≫
            (f.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat) = _
          rw [hcomp_f]
          exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))
      _ = (Q.residueFieldCongr hι).inv ≫
            ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω)) ≫ Dτ := by
          rw [heq_f]
          exact congrArg ((Q.residueFieldCongr hι).inv ≫
              ι.residueFieldMap (eτ (IsLocalRing.closedPoint Ω)) ≫ ·)
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ Dτ)
                (Iso.hom_inv_id ((Spec L).residueFieldCongr hfp))).trans
                (Category.id_comp _)))
      _ = (Q.residueFieldCongr hι).inv ≫ Dτει := by
          simp only [Category.assoc, hcomp_ιτ]
      _ = CommRingCat.ofHom τ.toRingHom := by
          rw [heq_ιτ]
          exact (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ CommRingCat.ofHom τ.toRingHom)
              (Iso.inv_hom_id (Q.residueFieldCongr hι))).trans
              (Category.id_comp _))
  have hdw : ∀ y : ↥L,
      Dw ((f.residueFieldMap (w (IsLocalRing.closedPoint Ω))).hom (eR y)) = τ y := by
    intro y
    have h : ((eRcat ≫
        (f.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat)).hom) y =
        τ.toRingHom y := by
      simp [hτcat]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  letI : Algebra ↥L ↥(π.U.residueField (w (IsLocalRing.closedPoint Ω))) :=
    ((f.residueFieldMap (w (IsLocalRing.closedPoint Ω))).hom.comp eR.toRingHom).toAlgebra
  obtain ⟨c0, hc0⟩ := (ConcreteCategory.bijective_of_isIso (aQ.residueFieldMap q)).2 a
  have hc0' : (aQ.residueFieldMap q).hom c0 = a := hc0
  let c' : ↥(U.residueField (gU (w (IsLocalRing.closedPoint Ω)))) :=
    ((U.residueFieldCongr hg).inv).hom c0
  let b : ↥(π.U.residueField (w (IsLocalRing.closedPoint Ω))) :=
    (gU.residueFieldMap (w (IsLocalRing.closedPoint Ω))).hom c'
  have hsep_b : IsSeparable ↥L b :=
    Stacks.EppTheorem.isSeparable_of_ringEquiv_square eR (RingEquiv.refl _)
      (fun y => by simp [RingHom.algebraMap_toAlgebra]) b
      (Algebra.IsSeparable.isSeparable _ b)
  have hσcat : (U.residueFieldCongr hg).inv ≫
      (gU.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat) =
      aQ.residueFieldMap q ≫ CommRingCat.ofHom σ.toRingHom := by
    have h1 : (w ≫ gU) (IsLocalRing.closedPoint Ω) = φσ (IsLocalRing.closedPoint Ω) := by
      rw [hwg]
    have h3 : (eσ ≫ ι) (IsLocalRing.closedPoint Ω) = q :=
      Scheme.fromSpecResidueField_apply q _
    let Dwg := (Scheme.SpecToEquivOfField Ω U (w ≫ gU)).snd
    let Dφ := (Scheme.SpecToEquivOfField Ω U φσ).snd
    let Dεσ := (Scheme.SpecToEquivOfField Ω Q (eσ ≫ ι)).snd
    have hcomp_g : gU.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat = Dwg :=
      (Scheme.descResidueField_stalkClosedPointTo_comp gU w).symm
    have heq_g : Dwg = (U.residueFieldCongr h1).hom ≫ Dφ := by
      have heq : Scheme.SpecToEquivOfField Ω U (w ≫ gU) =
          Scheme.SpecToEquivOfField Ω U φσ := by rw [hwg]
      obtain ⟨e, he⟩ := (Scheme.SpecToEquivOfField_eq_iff).mp heq
      exact he
    have hcomp_φ : aQ.residueFieldMap ((eσ ≫ ι) (IsLocalRing.closedPoint Ω)) ≫ Dεσ = Dφ :=
      (Scheme.descResidueField_stalkClosedPointTo_comp aQ (eσ ≫ ι)).symm
    have heq_σ : Dεσ = (Q.residueFieldCongr h3).hom ≫ CommRingCat.ofHom σ.toRingHom := by
      have heq : Scheme.SpecToEquivOfField Ω Q (eσ ≫ ι) =
          ⟨q, CommRingCat.ofHom σ.toRingHom⟩ := by
        have h1 : eσ ≫ ι =
            (Scheme.SpecToEquivOfField Ω Q).invFun ⟨q, CommRingCat.ofHom σ.toRingHom⟩ := rfl
        rw [h1]
        exact (Scheme.SpecToEquivOfField Ω Q).right_inv _
      obtain ⟨e, he⟩ := (Scheme.SpecToEquivOfField_eq_iff).mp heq
      exact he
    have hcongr_self : ∀ {Y : Scheme.{u}} {x : ↥Y} (e : x = x),
        (Y.residueFieldCongr e).hom = 𝟙 _ := by
      intro Y x e
      rw [show e = rfl from rfl]
      simp
    have key : (U.residueFieldCongr (hg.symm.trans h1)).hom ≫
        aQ.residueFieldMap ((eσ ≫ ι) (IsLocalRing.closedPoint Ω)) =
        aQ.residueFieldMap q ≫ (Q.residueFieldCongr h3).inv := by
      refine (CategoryTheory.cancel_mono (Q.residueFieldCongr h3).hom).mp ?_
      calc ((U.residueFieldCongr (hg.symm.trans h1)).hom ≫
            aQ.residueFieldMap ((eσ ≫ ι) (IsLocalRing.closedPoint Ω))) ≫
            (Q.residueFieldCongr h3).hom
          = (U.residueFieldCongr (hg.symm.trans h1)).hom ≫
              ((U.residueFieldCongr (congrArg aQ h3)).hom ≫ aQ.residueFieldMap q) :=
            (Category.assoc _ _ _).trans
              (congrArg _ (Scheme.Hom.residueFieldMap_congr' h3))
        _ = aQ.residueFieldMap q :=
            (Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ aQ.residueFieldMap q)
                (Scheme.residueFieldCongr_trans_hom U _ _)).trans
                ((congrArg (· ≫ aQ.residueFieldMap q) (hcongr_self _)).trans
                  (Category.id_comp _)))
        _ = (aQ.residueFieldMap q ≫ (Q.residueFieldCongr h3).inv) ≫
              (Q.residueFieldCongr h3).hom :=
            ((Category.assoc _ _ _).trans
              ((congrArg (aQ.residueFieldMap q ≫ ·)
                (Iso.inv_hom_id (Q.residueFieldCongr h3))).trans
                (Category.comp_id _))).symm
    calc (U.residueFieldCongr hg).inv ≫
        (gU.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat)
        = (U.residueFieldCongr (hg.symm.trans h1)).hom ≫ Dφ := by
          rw [hcomp_g, heq_g]
          exact (Category.assoc _ _ _).symm.trans
            (congrArg (· ≫ Dφ)
              ((congrArg (· ≫ (U.residueFieldCongr h1).hom)
                (Scheme.residueFieldCongr_inv hg)).trans
                (Scheme.residueFieldCongr_trans_hom U _ _)))
      _ = (U.residueFieldCongr (hg.symm.trans h1)).hom ≫
            (aQ.residueFieldMap ((eσ ≫ ι) (IsLocalRing.closedPoint Ω)) ≫ Dεσ) :=
          congrArg _ hcomp_φ.symm
      _ = aQ.residueFieldMap q ≫ (Q.residueFieldCongr h3).inv ≫ Dεσ :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ Dεσ) key).trans (Category.assoc _ _ _))
      _ = aQ.residueFieldMap q ≫ CommRingCat.ofHom σ.toRingHom := by
          rw [heq_σ]
          exact congrArg _
            ((Category.assoc _ _ _).symm.trans
              ((congrArg (· ≫ CommRingCat.ofHom σ.toRingHom)
                (Iso.inv_hom_id (Q.residueFieldCongr h3))).trans
                (Category.id_comp _)))
  have hσval : Dw b = σ a := by
    have h : (((U.residueFieldCongr hg).inv ≫
        (gU.residueFieldMap (w (IsLocalRing.closedPoint Ω)) ≫ Dwcat)).hom) c0 =
        σ.toRingHom a := by
      rw [hσcat]
      show σ.toRingHom ((aQ.residueFieldMap q).hom c0) = σ.toRingHom a
      rw [hc0']
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  letI : Algebra ↥L Ω := τ.toAlgebra
  let Φ : ↥(π.U.residueField (w (IsLocalRing.closedPoint Ω))) →ₐ[↥L] Ω :=
    { toRingHom := Dw
      commutes' := by
        intro y
        simpa [RingHom.algebraMap_toAlgebra] using hdw y }
  have hfin := IsSeparable.map Φ (RingHom.injective Φ.toRingHom) hsep_b
  rw [show Φ b = σ a from hσval] at hfin
  exact hfin

end HodgeAtoms.Stack
