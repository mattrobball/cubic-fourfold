module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
import TauCeti.AlgebraicGeometry.AffineGroupScheme.HopfSpec
import TauCeti.AlgebraicGeometry.AffineGroupScheme.BaseChange.Basic
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.Topology.Connected.Clopen
import TauCeti.AlgebraicGeometry.Geometrically.Connected
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.SmoothConnected
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Ring.ULift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- The integral split torus is geometrically connected. -/
theorem groupScheme_splitTorus_geometricallyConnected (ι : Type u) [Finite ι] :
    GeometricallyConnected (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι).X.hom := by
  show GeometricallyConnected
    (TauCeti.DiagonalizableGroup.groupScheme (ULift.{u} ℤ)
      (TauCeti.SplitTorus.characterGroup ι)).X.hom
  rw [TauCeti.DiagonalizableGroup.groupScheme_def]
  refine (TauCeti.morphismProperty_hopfSpec_obj_X_hom_iff (ULift.{u} ℤ)
    (P := @GeometricallyConnected) _).mpr ?_
  rw [GeometricallyConnected.eq_geometrically]
  rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  change ConnectedSpace (Limits.pullback (C := Scheme)
    (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) (MonoidAlgebra (ULift.{u} ℤ) (Multiplicative (ι →₀ ℤ))))))
    (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) K))))
  have hdom : IsDomain (MonoidAlgebra K (Multiplicative (ι →₀ ℤ))) :=
    NoZeroDivisors.to_isDomain _
  let H : CommHopfAlgCat (ULift.{u} ℤ) :=
    (TauCeti.DiagonalizableGroup.coordinateRing (ULift.{u} ℤ)
      (TauCeti.SplitTorus.characterGroup ι)).obj
  haveI : ConnectedSpace (PrimeSpectrum
      (TauCeti.CommHopfAlgCat.baseChange (K := K) H)) :=
    TauCeti.DiagonalizableGroup.connectedSpace_primeSpectrum_baseChange_coordinateRing
      (ULift.{u} ℤ) K (TauCeti.SplitTorus.characterGroup ι)
  let hspec := (AlgebraicGeometry.hopfSpec (CommRingCat.of (ULift.{u} ℤ))).obj
    (Opposite.op H)
  let eG := TauCeti.AffineGroupSchemeCat.hopfSpecBaseChangeGrpIso
    (R := ULift.{u} ℤ) (S := K) H
  let eScheme : ((Over.pullback (Spec.map (CommRingCat.ofHom
      (algebraMap (ULift.{u} ℤ) K)))).mapGrp.obj hspec).X.left ≅
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj
        (Opposite.op (TauCeti.CommHopfAlgCat.baseChange (K := K) H))).X.left :=
    ((CategoryTheory.Grp.forget (Over (Spec (CommRingCat.of K)))) ⋙
      (CategoryTheory.Over.forget (Spec (CommRingCat.of K)))).mapIso eG
  let eTotal : Limits.pullback
      (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) H)))
      (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) K))) ≅
      ((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj
        (Opposite.op (TauCeti.CommHopfAlgCat.baseChange (K := K) H))).X.left :=
    (Limits.pullback.congrHom (TauCeti.hopfSpec_obj_X_hom (ULift.{u} ℤ) H) rfl).symm ≪≫ eScheme
  have htarget : ConnectedSpace
      ↥(((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj
        (Opposite.op (TauCeti.CommHopfAlgCat.baseChange (K := K) H))).X.left) := by
    change ConnectedSpace
      (PrimeSpectrum (TauCeti.CommHopfAlgCat.baseChange (K := K) H))
    infer_instance
  exact (Scheme.homeoOfIso eTotal).connectedSpace_iff.mpr htarget

/-- The split torus over a scheme `S` is geometrically connected. -/
theorem splitTorusOver_geometricallyConnected (S : Scheme.{u}) (ι : Type u) [Finite ι] :
    GeometricallyConnected (splitTorusOver S ι).X.hom := by
  haveI : GeometricallyConnected
      (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι).X.hom :=
    groupScheme_splitTorus_geometricallyConnected ι
  change GeometricallyConnected (Limits.pullback.snd
    (TauCeti.SplitTorus.groupScheme (ULift.{u} ℤ) ι).X.hom
    (specULiftZIsTerminal.from S))
  exact inferInstance

/-- A split torus over a scheme `S` is geometrically connected. -/
theorem isSplitTorusOver_geometricallyConnected {S : Scheme.{u}} {T' : Grp (Over S)}
    (hT' : IsSplitTorusOver T') : GeometricallyConnected T'.X.hom := by
  obtain ⟨ι, hfin, ⟨e⟩⟩ := hT'
  haveI : Finite ι := hfin
  have hbase : GeometricallyConnected (splitTorusOver S ι).X.hom :=
    splitTorusOver_geometricallyConnected S ι
  let eL : T'.X.left ≅ (splitTorusOver S ι).X.left :=
    (CategoryTheory.Grp.forget (Over S) ⋙ CategoryTheory.Over.forget S).mapIso e
  have hw : eL.hom ≫ (splitTorusOver S ι).X.hom = T'.X.hom := by
    change e.hom.hom.hom.left ≫ (splitTorusOver S ι).X.hom = T'.X.hom
    exact CategoryTheory.Over.w e.hom.hom.hom
  haveI : IsIso eL.hom := inferInstance
  have h := (CategoryTheory.MorphismProperty.cancel_left_of_respectsIso
    (P := @GeometricallyConnected) eL.hom (splitTorusOver S ι).X.hom).mpr hbase
  rw [hw] at h
  exact h

/-- Any clopen of a split-torus base change containing the unit section is all of it. -/
theorem splitTorusOver_clopen_of_unit {S : Scheme.{u}} {T' : Grp (Over S)}
    (hT' : IsSplitTorusOver T') (U : Over S)
    (O : (Limits.pullback (C := Scheme) T'.X.hom U.hom).Opens)
    (hOclosed : IsClosed (O : Set (Limits.pullback (C := Scheme) T'.X.hom U.hom)))
    (hunit : Set.range (Limits.pullback.lift (U.hom ≫ (MonObj.one (X := T'.X)).left) (𝟙 U.left)
      (by simp [Category.assoc, Over.w])) ⊆
        (O : Set (Limits.pullback (C := Scheme) T'.X.hom U.hom))) :
    (O : Set (Limits.pullback (C := Scheme) T'.X.hom U.hom)) = Set.univ := by
  haveI : GeometricallyConnected T'.X.hom := isSplitTorusOver_geometricallyConnected hT'
  let η : U.left ⟶ Limits.pullback T'.X.hom U.hom :=
    Limits.pullback.lift (U.hom ≫ (MonObj.one (X := T'.X)).left) (𝟙 U.left)
      (by simp [Category.assoc, Over.w])
  apply Set.eq_univ_of_forall
  intro z
  let u : U.left := (Limits.pullback.snd T'.X.hom U.hom) z
  let g : Spec (U.left.residueField u) ⟶ U.left := U.left.fromSpecResidueField u
  let f : Limits.pullback T'.X.hom U.hom ⟶ U.left :=
    Limits.pullback.snd T'.X.hom U.hom
  let F : Scheme.{u} := Limits.pullback f g
  haveI : GeometricallyConnected f := inferInstance
  have hpb : IsPullback (Limits.pullback.fst f g)
      (Limits.pullback.snd f g) f g := IsPullback.of_hasPullback f g
  haveI : ConnectedSpace F :=
    (GeometricallyConnected.geometrically_connectedSpace (f := f)) g
      (Limits.pullback.fst f g) (Limits.pullback.snd f g) hpb
  have hclopen : IsClopen
      ((Limits.pullback.fst f g) ⁻¹'
        (O : Set (Limits.pullback (C := Scheme) T'.X.hom U.hom))) :=
    ⟨hOclosed.preimage (Limits.pullback.fst f g).continuous,
      O.isOpen.preimage (Limits.pullback.fst f g).continuous⟩
  have hnonempty :
      ((Limits.pullback.fst f g) ⁻¹'
        (O : Set (Limits.pullback (C := Scheme) T'.X.hom U.hom))).Nonempty := by
    let w0 : Spec (U.left.residueField u) ⟶ F :=
      Limits.pullback.lift (g ≫ η) (𝟙 _) (by
        simp only [f, η, Category.assoc, Limits.pullback.lift_snd, Category.comp_id,
          Category.id_comp])
    obtain ⟨ξ⟩ : Nonempty (Spec (U.left.residueField u)) := inferInstance
    refine ⟨w0 ξ, ?_⟩
    change (Limits.pullback.fst f g) (w0 ξ) ∈ O
    have hfst : (Limits.pullback.fst f g) (w0 ξ) = η u := by
      have h1 : Limits.pullback.fst f g (w0 ξ) = (g ≫ η) ξ := by
        rw [← Scheme.Hom.comp_apply, Limits.pullback.lift_fst]
      have h2 : (g ≫ η) ξ = η u := by
        change η (U.left.fromSpecResidueField u ξ) = η u
        rw [Scheme.fromSpecResidueField_apply]
      exact h1.trans h2
    rw [hfst]
    exact hunit ⟨u, rfl⟩
  have hpre :
      (Limits.pullback.fst f g) ⁻¹' (O : Set (Limits.pullback (C := Scheme) T'.X.hom U.hom)) =
        Set.univ :=
    IsClopen.eq_univ hclopen hnonempty
  obtain ⟨ξ⟩ : Nonempty (Spec (U.left.residueField u)) := inferInstance
  have hu : f z = g ξ := by
    change (Limits.pullback.snd T'.X.hom U.hom) z =
      U.left.fromSpecResidueField u ξ
    rw [Scheme.fromSpecResidueField_apply]
  obtain ⟨w, hw1, hw2⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) z ξ hu
  have hmem :
      w ∈ (Limits.pullback.fst f g) ⁻¹'
        (O : Set (Limits.pullback (C := Scheme) T'.X.hom U.hom)) := by
    rw [hpre]
    trivial
  simpa [Set.mem_preimage, hw1] using hmem

end HodgeAtoms
