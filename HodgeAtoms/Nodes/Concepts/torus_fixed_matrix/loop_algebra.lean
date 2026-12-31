module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.affine_points
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.RingHom.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.actionLoop_isomPointwise
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity_unramified
import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

open Stack.StacksBridge

/-- Isomorphisms of two objects of a separated Deligne–Mumford stack over an affine scheme are
represented by a finite unramified algebra. -/
theorem exists_isomAlgebra {K : Type u} [Field K]
    {Z : Stack.StackOver (Spec (CommRingCat.of K))} (hDM : IsDeligneMumford Z.X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack Z) (L : Type u) [CommRing L]
    (p t : StackInGroupoids.Hom (Stack.schemeStack (Spec (CommRingCat.of L))) Z.X)
    (hpt : Pseudofunctor.StrongTrans.vcomp p Z.toBase =
      Pseudofunctor.StrongTrans.vcomp t Z.toBase) :
    ∃ (C : Type u) (_ : CommRing C) (s : L →+* C), s.Finite ∧ s.FormallyUnramified ∧
      ∃ e : yoneda.obj (Spec (CommRingCat.of C)) ≅ isomPointwise p t,
        e.hom ≫ isomPointwiseToBase p t = yoneda.map (Spec.map (CommRingCat.ofHom s)) := by
  obtain ⟨I, q, hq, e, he⟩ := Stack.exists_finite_isomScheme hDM hSep _ p t
    (congrArg (fun k : (Stack.schemeStack (Spec (CommRingCat.of L))).toSchPseudofunctor.StrongTrans
        (Stack.schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor =>
      Stack.pt (yoneda.obj _) ((k.app (.mk (op (Spec (CommRingCat.of L))))).toFunctor.obj (mapObj (𝟙 _)))) hpt)
  have hu := EquivariantFixedComponentData.formallyUnramified_of_finite_isomPointwise hDM _ p t
    I q e he
  have hI : IsAffine I := isAffine_of_isAffineHom q
  let C := Γ(I, ⊤)
  let s : CommRingCat.of L ⟶ C := Spec.preimage (I.isoSpec.inv ≫ q)
  have hs : Spec.map s = I.isoSpec.inv ≫ q := Spec.map_preimage _
  have h1 : IsFinite (Spec.map s) := by rw [hs]; infer_instance
  have h2 : FormallyUnramified (Spec.map s) := by
    rw [hs]
    exact HasRingHomProperty.comp_of_isOpenImmersion (P := @FormallyUnramified) _ _ hu
  refine ⟨C, inferInstance, s.hom, (IsFinite.SpecMap_iff _).mp h1,
    (HasRingHomProperty.Spec_iff (P := @FormallyUnramified)).mp h2,
    yoneda.mapIso I.isoSpec.symm ≪≫ e, ?_⟩
  change (yoneda.map I.isoSpec.inv ≫ e.hom) ≫ _ = yoneda.map (Spec.map s)
  rw [Category.assoc, he, hs, Functor.map_comp]

/-- Loops over the labels of points of a split torus over an affine base are the points of a
finite unramified algebra over the coordinate ring of the torus, naturally in the test scheme. -/
theorem exists_loopAlgebra {K : Type u} [Field K] {T : Grp (Over (Spec (CommRingCat.of K)))}
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    {A₀ I : Type u} [CommRing A₀] (b : Spec (CommRingCat.of A₀) ⟶ Spec (CommRingCat.of K))
    (Z : (Over (Spec (CommRingCat.of A₀)))ᵒᵖ ⥤ A.action.Grothendieck)
    (label : ∀ D : Over (Spec (CommRingCat.of A₀)), (D ⟶ (torusSpec A₀ I).X) →
      ((Z.obj (op D)).base ⟶ (Z.obj (op D)).base))
    (hbase : Z ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (Over.map b).op ⋙ (yonedaGrp.obj T).singleObjSection.toFunctor)
    (hvert : ∀ D a, (label D a).base = 𝟙 _)
    (hnat : ∀ {D E : Over (Spec (CommRingCat.of A₀))} (f : E ⟶ D) (a : D ⟶ (torusSpec A₀ I).X),
      label D a ≫ (Z.map f.op).base = (Z.map f.op).base ≫ label E (f ≫ a)) :
    ∃ (C : Type u) (_ : CommRing C) (s : MonoidAlgebra A₀ (Multiplicative (I →₀ ℤ)) →+* C),
      s.Finite ∧ s.FormallyUnramified ∧
      ∃ Θ : ∀ (D : Over (Spec (CommRingCat.of A₀))) (a : D ⟶ (torusSpec A₀ I).X),
          {m : Z.obj (op D) ⟶ Z.obj (op D) // m.base = label D a} ≃
          {l : D.left ⟶ Spec (CommRingCat.of C) // l ≫ Spec.map (CommRingCat.ofHom s) = a.left},
        ∀ {D E : Over (Spec (CommRingCat.of A₀))} (f : E ⟶ D) (a : D ⟶ (torusSpec A₀ I).X)
          (a' : E ⟶ (torusSpec A₀ I).X) (_ : f ≫ a = a') m n,
          f.left ≫ (Θ D a m).val = (Θ E a' n).val ↔
            m.val ≫ Z.map f.op = Z.map f.op ≫ n.val := by
  obtain ⟨p, t, hpt, φ, hφ⟩ :=
    actionLoop_isomPointwise X A b (torusSpec A₀ I) Z label hbase hvert hnat
  obtain ⟨C, hC, s, hs, hu, e, he⟩ := exists_isomAlgebra hDM hSep _ p t hpt
  let ψ (D : Over (Spec (CommRingCat.of A₀))) (a : D ⟶ (torusSpec A₀ I).X) :
      {m : yoneda.obj D.left ⟶ isomPointwise p t //
        m ≫ isomPointwiseToBase p t = yoneda.map a.left} ≃
      {l : D.left ⟶ Spec (CommRingCat.of C) // l ≫ Spec.map (CommRingCat.ofHom s) = a.left} :=
    { toFun := fun m => ⟨yoneda.preimage (m.val ≫ e.inv), yoneda.map_injective (by
        rw [Functor.map_comp, Functor.map_preimage, ← he]
        exact (Category.assoc _ _ _).trans
          ((congrArg (m.val ≫ ·) (e.inv_hom_id_assoc _)).trans m.property))⟩
      invFun := fun l => ⟨yoneda.map l.val ≫ e.hom, by
        exact (Category.assoc _ _ _).trans ((congrArg (yoneda.map l.val ≫ ·) he).trans
          ((yoneda.map_comp _ _).symm.trans (congrArg yoneda.map l.property)))⟩
      left_inv := fun m => Subtype.ext (by
        exact (congrArg (· ≫ e.hom) (yoneda.map_preimage _)).trans ((Category.assoc _ _ _).trans
          ((congrArg (m.val ≫ ·) e.inv_hom_id).trans (Category.comp_id _))))
      right_inv := fun l => Subtype.ext (yoneda.map_injective (by
        change yoneda.map (yoneda.preimage _) = yoneda.map l.val
        rw [Functor.map_preimage]
        change (yoneda.map l.val ≫ e.hom) ≫ e.inv = _
        rw [Category.assoc, e.hom_inv_id, Category.comp_id])) }
  have hψ (D a) (m) : yoneda.map (ψ D a m).val ≫ e.hom = m.val :=
    congrArg Subtype.val ((ψ D a).symm_apply_apply m)
  refine ⟨C, hC, s, hs, hu, fun D a => (φ D a).trans (ψ D a), ?_⟩
  intro D E f a a' ha m n
  subst ha
  rw [← hφ f a m n, ← hψ, ← hψ]
  refine ⟨fun h => ?_, fun h => yoneda.map_injective ((cancel_mono e.hom).mp ?_)⟩
  · exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ e.hom) ((yoneda.map_comp _ _).symm.trans (congrArg yoneda.map h)))
  · exact (congrArg (· ≫ e.hom) (yoneda.map_comp _ _)).trans ((Category.assoc _ _ _).trans h)

end HodgeAtoms
