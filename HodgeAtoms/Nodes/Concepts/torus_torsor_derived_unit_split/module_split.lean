module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.Topology.Algebra.ProperAction.Basic


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.simultaneous
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.natural_family
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_glue
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
import Mathlib.Tactic.Choose

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped MonObj Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The split torus over `Spec R` is affine, flat and locally of finite presentation. -/
theorem splitTorus_groupScheme_affine_flat_lfp (R : Type u) [CommRing R] (r : ℕ) :
    IsAffineHom (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X.hom ∧
    Flat (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X.hom ∧
    LocallyOfFinitePresentation (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X.hom := by
  let S := Spec (CommRingCat.of R)
  let T := TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))
  let eT : (HodgeAtoms.splitTorusOver S (ULift.{u} (Fin r))).X ≅ T.X :=
    (Grp.forget (Over S)).mapIso (HodgeAtoms.splitTorusOverSpecIso R (ULift.{u} (Fin r)))
  have : IsIso eT.hom.left := ((Over.forget S).mapIso eT).isIso_hom
  have hTmap : T.X.hom =
      inv eT.hom.left ≫ (HodgeAtoms.splitTorusOver S (ULift.{u} (Fin r))).X.hom := by
    have hw := Over.w eT.hom
    rw [← hw, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  change IsAffineHom T.X.hom ∧ Flat T.X.hom ∧ LocallyOfFinitePresentation T.X.hom
  rw [hTmap]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- The split torus over `Spec R` is, as a group, the spectrum of the group algebra of its
character lattice. -/
theorem splitTorus_groupScheme_iso_hopfSpec (R : Type u) [CommRing R] (r : ℕ) :
    ∃ e : (TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r))).X ≅
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (CommHopfAlgCat.of R
          (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))))).X,
      IsMonHom e.hom := by
  have h : TauCeti.SplitTorus.groupScheme R (ULift.{u} (Fin r)) =
      (AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
        (Opposite.op (CommHopfAlgCat.of R
          (MonoidAlgebra R (Multiplicative (ULift.{u} (Fin r) →₀ ℤ))))) :=
    TauCeti.DiagonalizableGroup.groupScheme_def R
      (TauCeti.SplitTorus.characterGroup (ULift.{u} (Fin r)))
  exact ⟨(Grp.forget (Over (Spec (CommRingCat.of R)))).mapIso (eqToIso h),
    ((CategoryTheory.Grp.forget₂Mon (Over (Spec (CommRingCat.of R)))).map
      (eqToIso h).hom).isMonHom_hom⟩

/-- An object of the slice extension over `U` whose structure map is `t` comes from an object of
the slice stack over `t`. -/
theorem exists_sliceExtension_mk {S : Scheme.{u}} (H : Over S) [GrpObj H] [IsCommMonObj H]
    [IsAffineHom H.hom] [Flat H.hom] [LocallyOfFinitePresentation H.hom] {U : Scheme.{u}}
    (x : (totalProj (quotientSlice H (Over.mk (𝟙 S)))).Fiber U) (t : U ⟶ S)
    (ht : SliceExtension.g x = t) :
    ∃ a : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk t),
      SliceExtension.mk (F := quotientSlice H (Over.mk (𝟙 S))) t a = x :=
  ⟨_, SliceExtension.mk_eta' x ht⟩

/-- The structure map of the point given by a morphism over `S` from `S` is the identity. -/
theorem sliceExtension_g_of_over {S : Scheme.{u}} (H : Over S) [GrpObj H] [IsCommMonObj H]
    [IsAffineHom H.hom] [Flat H.hom] [LocallyOfFinitePresentation H.hom]
    (e : StackOver.Hom (schemeOverStack (Over.mk (𝟙 S))) (quotientStackOver H (Over.mk (𝟙 S)))) :
    SliceExtension.g (F := quotientSlice H (Over.mk (𝟙 S)))
      ((e.left.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) = 𝟙 S := by
  have hw : e.left.vcomp (quotientStackOver H (Over.mk (𝟙 S))).toBase = schemeStackMap (𝟙 S) :=
    CategoryTheory.Over.w e
  have happ := congrArg (fun k : (schemeStack S).toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor =>
      pt (yoneda.obj S) ((k.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) hw
  refine happ.trans ?_
  rw [HodgeAtoms.schemeStackMap_def]
  exact Category.id_comp (𝟙 S)

/-- Descent of the identity-weight retraction, for a group with a given isomorphism to the
spectrum of a group algebra and a chosen family of affine etale charts of the base. -/
theorem module_split_of_charts {R Λ : Type u} [CommRing R] [CommGroup Λ]
    (H : Over (Spec (CommRingCat.of R))) [GrpObj H] [IsCommMonObj H] [IsAffineHom H.hom]
    [Flat H.hom] [LocallyOfFinitePresentation H.hom]
    (eH : H ≅ ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X) [IsMonHom eH.hom]
    {P Z : StackInGroupoids.{u}} (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {I : Type*} (U : I → Scheme.{u})
    (v : ∀ i, (schemeStack (U i)).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hU : ∀ i, IsAffine (U i))
    (hall : ∀ (A : Scheme.{u}) [IsAffine A]
      (w : (schemeStack A).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      (hw : IsRepresentableWith (HoldsViaSome @Etale) w),
      ∃ i, (⟨AlgSpace.ofScheme.obj (U i), v i, hv i⟩ :
        AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) = ⟨AlgSpace.ofScheme.obj A, w, hw⟩)
    (D : ∀ i, SpaceRep q (v i))
    (t : ∀ i, U i ⟶ Spec (CommRingCat.of R))
    (a : QuotientStackObj H (Over.mk (𝟙 (Spec (CommRingCat.of R))))
      (Over.mk (𝟙 (Spec (CommRingCat.of R)))))
    (b : ∀ i, QuotientStackObj H (Over.mk (𝟙 (Spec (CommRingCat.of R)))) (Over.mk (t i))) :
    let F := quotientSlice H (Over.mk (𝟙 (Spec (CommRingCat.of R))))
    ∀ (z : Z.toSchPseudofunctor ⟶ sliceExtension F)
      (e : (schemeStack (Spec (CommRingCat.of R))).toSchPseudofunctor ⟶ sliceExtension F)
      (_ : SliceExtension.mk (F := F) (𝟙 _) a = (e.app ⟨op _⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩)
      (_ : ∀ i, SliceExtension.mk (F := F) (t i) (b i) =
        ((v i ≫ z).app ⟨op (U i)⟩).toFunctor.obj ⟨⟨𝟙 (U i)⟩⟩)
      (L : P.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} z e)
      (_ : q ≅ L ≫ TauCeti.Stack.twoFiberProduct.fst.{u+1,u} z e)
      (_ : ∀ A : Scheme.{u}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence),
      Nonempty (SplitMono (Sheaf.moduleDirectImageLaxMonoidalEpsilon
        (inducedEtaleRingedToposMorphism q hZ hP))) := by
  intro F z e ha hb L θ hL
  obtain ⟨W, π, act, hT, Y, j, s, hπ, hj, hchange⟩ :=
    simultaneous_torsor_charts H U t a b hP hZ q v hv D z e ha hb L θ hL
  obtain ⟨ρ, hl, hr, hn⟩ := natural_affine_torsor_retractions eH
    (fun i => Over.mk (t i)) W π act hT hU hπ
  refine split_module_epsilon_of_chart_retractions q hZ hP U (fun i => (W i).left)
    v hv Y j (fun i => (π i).left) ρ hl hr s hj hall ?_
  intro i i' d
  obtain ⟨f, u, k, hf, hu, hm, hj', hk⟩ := hchange i i' d
  exact ⟨f, u.left, k.left, hf, hj', hk, hn i i' u k hu hm⟩

/-- Descent of the identity-weight retraction for a pullback of a point of the classifying stack
of a group with a given isomorphism to the spectrum of a group algebra, when every pullback to a
scheme over the base is represented by a space. -/
theorem module_split_of_cartesian {R Λ : Type u} [CommRing R] [CommGroup Λ]
    (H : Over (Spec (CommRingCat.of R))) [GrpObj H] [IsCommMonObj H] [IsAffineHom H.hom]
    [Flat H.hom] [LocallyOfFinitePresentation H.hom]
    (eH : H ≅ ((AlgebraicGeometry.hopfSpec (CommRingCat.of R)).obj
      (op (CommHopfAlgCat.of R (MonoidAlgebra R Λ)))).X) [IsMonHom eH.hom]
    {P Z : StackOver (Spec (CommRingCat.of R))} (q : StackOver.Hom P Z)
    (hP : IsDeligneMumford P.X) (hZ : IsDeligneMumford Z.X)
    (z : StackOver.Hom Z (quotientStackOver H (Over.mk (𝟙 (Spec (CommRingCat.of R))))))
    (e : StackOver.Hom (schemeOverStack (Over.mk (𝟙 (Spec (CommRingCat.of R)))))
      (quotientStackOver H (Over.mk (𝟙 (Spec (CommRingCat.of R))))))
    (p : StackOver.Hom P (schemeOverStack (Over.mk (𝟙 (Spec (CommRingCat.of R))))))
    (hcart : IsTwoCartesian q.left p.left z.left e.left)
    (hD : ∀ (U : Scheme.{u}) (v : (schemeStack U).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor),
      Nonempty (SpaceRep q.left v)) :
    Nonempty (SplitMono (Sheaf.moduleDirectImageLaxMonoidalEpsilon
      (inducedEtaleRingedToposMorphism q.left hZ hP))) := by
  let I := Σ U : Scheme.{u}, Σ v : (schemeStack U).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor,
    PLift (IsAffine U ∧ IsRepresentableWith (HoldsViaSome @Etale) v)
  obtain ⟨cell, hlift⟩ := hcart.exists_lift_isEquivalence
  obtain ⟨a, ha⟩ := exists_sliceExtension_mk H _ (𝟙 _) (sliceExtension_g_of_over H e)
  choose b hb using fun i : I => exists_sliceExtension_mk H
    (((i.2.1 ≫ z.left).app ⟨op i.1⟩).toFunctor.obj ⟨⟨𝟙 i.1⟩⟩) _ rfl
  exact module_split_of_charts H eH q.left hP hZ (fun i : I => i.1) (fun i => i.2.1)
    (fun i => i.2.2.down.2) (fun i => i.2.2.down.1)
    (fun A hA w hw => ⟨⟨A, w, ⟨hA, hw⟩⟩, rfl⟩) (fun i => (hD i.1 i.2.1).some) _ a b
    z.left e.left ha hb
    (TauCeti.Stack.twoFiberProduct.lift.{u+1,u} z.left e.left q.left p.left cell)
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u+1,u} z.left e.left q.left p.left cell).symm
    hlift

/-- Descent of the identity-weight retraction for a pullback of a point
of the classifying stack of a split torus. -/
theorem torusTorsor_module_split {R : Type u} [CommRing R] (r : ℕ)
    {P Z : StackOver (Spec (CommRingCat.of R))} (q : StackOver.Hom P Z)
    (hP : IsDeligneMumford P.X) (hZ : IsDeligneMumford Z.X) :
    let S := Spec (CommRingCat.of R)
    let T := TauCeti.SplitTorus.groupScheme R (ULift (Fin r))
    let point := Over.mk (𝟙 S)
    let B := quotientStackOver T.X point
    ∀ (z : StackOver.Hom Z B) (e : StackOver.Hom (schemeOverStack point) B)
      (p : StackOver.Hom P (schemeOverStack point)),
      IsTwoCartesian q.left p.left z.left e.left →
      Nonempty (SplitMono (Sheaf.moduleDirectImageLaxMonoidalEpsilon
        (inducedEtaleRingedToposMorphism q.left hZ hP))) := by
  intro S T point B z e p hcart
  obtain ⟨hA, hF, hf⟩ := splitTorus_groupScheme_affine_flat_lfp R r
  have : IsCommMonObj T.X := splitTorus_groupScheme_isCommMonObj (R := R) r
  obtain ⟨eH, heH⟩ := splitTorus_groupScheme_iso_hopfSpec R r
  exact module_split_of_cartesian T.X eH q hP hZ z e p hcart fun U v =>
    (torusTorsor_testSchemeModel_exists r q z e p hcart U v).elim fun M _ => ⟨M.rep⟩

end HodgeAtoms.Stack
