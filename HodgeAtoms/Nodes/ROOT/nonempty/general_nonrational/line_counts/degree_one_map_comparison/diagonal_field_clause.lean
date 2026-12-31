module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.ContinuousMap.Ordered
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.AlgebraicGeometry.Scheme.Normal

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- A field-valued evaluation outside the pulled-back diagonal complement lies on the diagonal. -/
@[blueprint "evaluation_diagonal_complement_field_clause"]
theorem evaluationDiagonalComplementFieldClause
    {B : Scheme.{0}} {Y P : Over B} [IsSeparated P.hom]
    (i : Y ⟶ P) [IsClosedImmersion i.left] :
    let ambient := P.left
    let ambientToBase := P.hom
    let Prod : Scheme.{0} := pullback ambientToBase ambientToBase
    let ambientDiagonal : ambient ⟶ Prod := pullback.diagonal ambientToBase
    let ambientOpen : Prod.Opens := ⟨(Set.range ambientDiagonal)ᶜ,
      isOpen_compl_iff.mpr ambientDiagonal.isClosedEmbedding.isClosed_range⟩
    let embedding := i.left
    let hi := Over.w i
    let X2 := schemePower Y 2
    let i2 : X2.left ⟶ Prod :=
      pullback.lift
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding)
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding)
        ((Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) embedding ambientToBase).trans
          ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) hi).trans
            ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
              ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
                ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) hi.symm).trans
                  (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) embedding
                    ambientToBase).symm)))))
    let diagX : Y.left ⟶ X2.left := (schemePowerLift Y 2 (fun _ => 𝟙 Y)).left
    let UXX : X2.left.Opens := i2 ⁻¹ᵁ ambientOpen
    let X2Stack : StackOver B :=
      ⟨schemeStack X2.left, schemeStackMap X2.hom⟩
    let UXXStack : StackOver B :=
      ⟨schemeStack UXX.toScheme, schemeStackMap (UXX.ι ≫ X2.hom)⟩
    let openMapXX : StackOver.Hom UXXStack X2Stack :=
      StackOver.Hom.mk' (schemeStackMap UXX.ι) (fun T a =>
        Category.assoc (pt (yoneda.obj UXX.toScheme) a) UXX.ι X2.hom)
    ∀ (M : StackOver B) (ev : StackOver.Hom M X2Stack),
      let U := StackOver.twoFibreProduct ev openMapXX
      let j := StackOver.twoFibreProductFst ev openMapXX
      ∀ (K : Type) [Field K]
        (x : M.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        (¬ ∃ u : U.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩,
          Nonempty ((j.left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj u ≅ x)) →
        ∃ p : Spec (CommRingCat.of K) ⟶ Y.left,
          p ≫ diagX =
            pt (yoneda.obj X2.left)
              ((ev.left.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj x) := by
  intro ambient ambientToBase Prod ambientDiagonal ambientOpen embedding hi X2 i2 diagX UXX
    X2Stack UXXStack openMapXX M ev U j K _ x hx
  classical
  let S : Scheme.{0} := Spec (CommRingCat.of K)
  let x2 := (ev.left.app ⟨op S⟩).toFunctor.obj x
  let z : S ⟶ X2.left := pt (yoneda.obj X2.left) x2
  have hnot : ¬ Set.range (⇑z) ⊆ (UXX : Set X2.left) := by
    intro hsub
    have hrange : Set.range (⇑z) ⊆ Set.range (⇑UXX.ι) := by
      rwa [Scheme.Opens.range_ι]
    let w : S ⟶ UXX.toScheme := IsOpenImmersion.lift UXX.ι z hrange
    have hw : w ≫ UXX.ι = z := IsOpenImmersion.lift_fac UXX.ι z hrange
    let uOpen : UXXStack.X.toSchPseudofunctor.obj ⟨op S⟩ :=
      (⟨⟨w⟩⟩ : ULift.{1} (Discrete (S ⟶ UXX.toScheme)))
    let uImg := (openMapXX.left.app ⟨op S⟩).toFunctor.obj uOpen
    have hptImg : pt (yoneda.obj X2.left) uImg = w ≫ UXX.ι := by
      rfl
    have heqObj : uImg = x2 := pt_injective (hptImg.trans hw)
    let iso : (ev.left.app ⟨op S⟩).toFunctor.obj x ≅
        (openMapXX.left.app ⟨op S⟩).toFunctor.obj uOpen :=
      eqToIso heqObj.symm
    let uP : U.X.toSchPseudofunctor.obj ⟨op S⟩ := ⟨x, uOpen, iso⟩
    have hj : (j.left.app ⟨op S⟩).toFunctor.obj uP ≅ x := Iso.refl _
    exact hx ⟨uP, ⟨hj⟩⟩
  have huniq : ∀ s : S, s = IsLocalRing.closedPoint K := fun s => Subsingleton.elim _ _
  have himg : z (IsLocalRing.closedPoint K) ∉ (UXX : Set X2.left) := by
    intro hin
    apply hnot
    rintro _ ⟨s, rfl⟩
    rw [huniq s]
    exact hin
  let q : S ⟶ Prod := z ≫ i2
  have hqnot : q (IsLocalRing.closedPoint K) ∉ (ambientOpen : Set Prod) := by
    intro hin
    apply himg
    rw [show (UXX : Set X2.left) = i2 ⁻¹' (ambientOpen : Set Prod) by rfl, Set.mem_preimage]
    have happ : (z ≫ i2) (IsLocalRing.closedPoint K) =
        i2 (z (IsLocalRing.closedPoint K)) :=
      Scheme.Hom.comp_apply z i2 _
    rw [← happ]
    exact hin
  have hdiagmem : q (IsLocalRing.closedPoint K) ∈ Set.range (⇑ambientDiagonal) := by
    have : q (IsLocalRing.closedPoint K) ∉ (Set.range (⇑ambientDiagonal))ᶜ := by
      simpa [ambientOpen] using hqnot
    simpa [Set.mem_compl_iff] using this
  obtain ⟨y, hy⟩ := hdiagmem
  set_option linter.style.haveILetI false in
  haveI : IsIso (ambientDiagonal.residueFieldMap y) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨RingHom.injective _, ?_⟩
    intro b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨r, rfl⟩ := ambientDiagonal.stalkMap_surjective y s
    refine ⟨Prod.residue (ambientDiagonal y) r, ?_⟩
    rw [← CommRingCat.comp_apply, Scheme.residue_residueFieldMap, CommRingCat.comp_apply]
    rfl
  let φ : Prod.residueField (q (IsLocalRing.closedPoint K)) ⟶ CommRingCat.of K :=
    Prod.descResidueField (Scheme.stalkClosedPointTo q)
  have hq : Spec.map φ ≫ Prod.fromSpecResidueField (q (IsLocalRing.closedPoint K)) = q :=
    Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K Prod q
  have hdiag' := ambientDiagonal.SpecMap_residueFieldMap_fromSpecResidueField y
  let ψ : ambient.residueField y ⟶ CommRingCat.of K :=
    inv (ambientDiagonal.residueFieldMap y) ≫ (Prod.residueFieldCongr hy).hom ≫ φ
  let r : S ⟶ ambient := Spec.map ψ ≫ ambient.fromSpecResidueField y
  have hr : r ≫ ambientDiagonal = q := by
    calc
      r ≫ ambientDiagonal =
          Spec.map ψ ≫ (ambient.fromSpecResidueField y ≫ ambientDiagonal) := by
        simp [r, Category.assoc]
      _ = Spec.map ψ ≫ (Spec.map (ambientDiagonal.residueFieldMap y) ≫
            Prod.fromSpecResidueField (ambientDiagonal y)) := by
        rw [hdiag']
      _ = Spec.map (ambientDiagonal.residueFieldMap y ≫ ψ) ≫
            Prod.fromSpecResidueField (ambientDiagonal y) := by
        rw [← Spec.map_comp_assoc]
      _ = Spec.map ((Prod.residueFieldCongr hy).hom ≫ φ) ≫
            Prod.fromSpecResidueField (ambientDiagonal y) := by
        have hψ : ambientDiagonal.residueFieldMap y ≫ ψ =
            (Prod.residueFieldCongr hy).hom ≫ φ := by
          simp [ψ, IsIso.hom_inv_id_assoc]
        rw [hψ]
      _ = Spec.map φ ≫ Spec.map (Prod.residueFieldCongr hy).hom ≫
            Prod.fromSpecResidueField (ambientDiagonal y) := by
        rw [Spec.map_comp, Category.assoc]
      _ = Spec.map φ ≫ Prod.fromSpecResidueField (q (IsLocalRing.closedPoint K)) := by
        rw [Scheme.residueFieldCongr_fromSpecResidueField hy]
      _ = q := hq
  have hfst : q ≫ pullback.fst ambientToBase ambientToBase = r := by
    rw [← hr, Category.assoc, pullback.diagonal_fst, Category.comp_id]
  have hsnd : q ≫ pullback.snd ambientToBase ambientToBase = r := by
    rw [← hr, Category.assoc, pullback.diagonal_snd, Category.comp_id]
  have hbase :
      (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding) ≫ ambientToBase =
        (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding) ≫ ambientToBase :=
    (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) embedding ambientToBase).trans
      ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ ·) hi).trans
        ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0).trans
          ((WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 1).symm.trans
            ((congrArg (WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ ·) hi.symm).trans
              (Category.assoc (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) embedding
                ambientToBase).symm))))
  have hi2fst : i2 ≫ pullback.fst ambientToBase ambientToBase =
      WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ embedding := by
    dsimp [i2]
    exact pullback.lift_fst _ _ hbase
  have hi2snd : i2 ≫ pullback.snd ambientToBase ambientToBase =
      WidePullback.π (fun _ : Fin 2 => Y.hom) 1 ≫ embedding := by
    dsimp [i2]
    exact pullback.lift_snd _ _ hbase
  have hproj :
      (z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0) ≫ embedding =
        (z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1) ≫ embedding :=
    (Category.assoc z (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) embedding).symm.trans <|
      (congrArg (z ≫ ·) hi2fst.symm).trans <|
        (Category.assoc z i2 (pullback.fst ambientToBase ambientToBase)).symm.trans <|
          hfst.trans <|
            hsnd.symm.trans <|
              (Category.assoc z i2 (pullback.snd ambientToBase ambientToBase)).trans <|
                (congrArg (z ≫ ·) hi2snd).trans <|
                  (Category.assoc z (WidePullback.π (fun _ : Fin 2 => Y.hom) 1) embedding).symm
  have htwo : z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0 =
      z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1 :=
    (cancel_mono embedding).mp hproj
  let p : S ⟶ Y.left := z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0
  refine ⟨p, ?_⟩
  apply WidePullback.hom_ext
  · intro t
    fin_cases t
    · have hπ0 : diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0 = 𝟙 Y.left := by
        change WidePullback.lift Y.hom (fun _ : Fin 2 => Over.Hom.left (𝟙 Y)) _ ≫
            WidePullback.π (fun _ : Fin 2 => Y.hom) 0 = 𝟙 Y.left
        rw [WidePullback.lift_π]
        simp
      calc
        (p ≫ diagX) ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0 =
            p ≫ (diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0) := Category.assoc _ _ _
        _ = p ≫ 𝟙 Y.left := by rw [hπ0]
        _ = p := Category.comp_id _
        _ = z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0 := rfl
    · have hπ1 : diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1 = 𝟙 Y.left := by
        change WidePullback.lift Y.hom (fun _ : Fin 2 => Over.Hom.left (𝟙 Y)) _ ≫
            WidePullback.π (fun _ : Fin 2 => Y.hom) 1 = 𝟙 Y.left
        rw [WidePullback.lift_π]
        simp
      calc
        (p ≫ diagX) ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1 =
            p ≫ (diagX ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1) := Category.assoc _ _ _
        _ = p ≫ 𝟙 Y.left := by rw [hπ1]
        _ = p := Category.comp_id _
        _ = z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 1 := htwo
  · have hπbase : WidePullback.π (fun _ : Fin 2 => Y.hom) 0 ≫ Y.hom =
        WidePullback.base (fun _ : Fin 2 => Y.hom) :=
      WidePullback.π_arrow (fun _ : Fin 2 => Y.hom) 0
    have hdiagBase : diagX ≫ WidePullback.base (fun _ : Fin 2 => Y.hom) = Y.hom := by
      change WidePullback.lift Y.hom (fun _ : Fin 2 => Over.Hom.left (𝟙 Y)) _ ≫
          WidePullback.base (fun _ : Fin 2 => Y.hom) = Y.hom
      rw [WidePullback.lift_base]
    calc
      (p ≫ diagX) ≫ WidePullback.base (fun _ : Fin 2 => Y.hom) =
          p ≫ Y.hom :=
        (Category.assoc p diagX (WidePullback.base (fun _ : Fin 2 => Y.hom))).trans
          (congrArg (p ≫ ·) hdiagBase)
      _ = (z ≫ WidePullback.π (fun _ : Fin 2 => Y.hom) 0) ≫ Y.hom := rfl
      _ = z ≫ WidePullback.base (fun _ : Fin 2 => Y.hom) :=
        (Category.assoc z (WidePullback.π (fun _ : Fin 2 => Y.hom) 0) Y.hom).trans
          (congrArg (z ≫ ·) hπbase)

end HodgeAtoms
