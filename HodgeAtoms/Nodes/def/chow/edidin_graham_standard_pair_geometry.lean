module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient_public.torsorObject
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.MvPolynomial
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.standard_pair
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.twist
import HodgeAtoms.Nodes.«def».chow.torus_character_line.classified
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.def.stack_layer.slice_extension

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "Point" => Over.mk (𝟙 S)
local notation "T" t:max => Grp.X (SplitTorus.groupScheme K (ULift (Fin t)))
local notation "V" n => Over.mk ((AffineSpace (ULift (Fin n)) S) ↘ S)
local notation "BT" t:max => quotientStackOver (T t) Point
local notation "hB" q => StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map q))

/-- The standard approximation scales each coordinate block by the corresponding torus
coordinate. Its good open is the locus of nonzero blocks, and its quotient map projectivizes
each block. The basis character lines give the positive twists on the respective factors. -/
@[blueprint "edidin_graham_standard_pair_geometry"]
theorem edidinGrahamStandardPair_geometry (t m : ℕ) (hm : 0 < m) :
    let A := MvPolynomial.homogeneousSubmodule (ULift.{u} (Fin m)) K
    let P : Over S := Over.mk (Proj.toSpecZero A ≫ Spec.map
      (CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (ULift.{u} (Fin m)) K).symm.toRingHom))
    let factors : ULift.{u} (Fin t) → Over S := fun _ => P
    ∃ (a : EdidinGrahamGoodPair (T t) m)
      (classifying : StackOver.Hom (hB a.quotient.hom) (BT t)),
      letI := a.action
      Nonempty
        ((classifying.left.app ⟨op a.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.quotient.left⟩⟩ ≅
          (show (BT t).X.toSchPseudofunctor.obj ⟨op a.quotient.left⟩ from
            SliceExtension.mk a.quotient.hom a.torsorObject)) ∧
      ∃ (e : a.quotient ≅ ∏ᶜ factors)
        (coords : ULift.{u} (Fin a.dimension) ≃ ULift.{u} (Fin t) × ULift.{u} (Fin m)),
        a.dimension = t * m ∧
        (∀ (R : Type u) [CommRing R] [Algebra K R]
            (g : (Spec (CommRingCat.of R)).asOver S ⟶ T t)
            (v : (Spec (CommRingCat.of R)).asOver S ⟶ V a.dimension)
            (i : ULift.{u} (Fin t)) (j : ULift.{u} (Fin m)),
          let x := AffineSpace.coord S (coords.symm (i, j))
          let gi : R := ↑(SplitTorus.schemePointsMulEquiv (R := K) (A := R) g i)
          let gi' : Γ(((Spec (CommRingCat.of R)).asOver S).left, ⊤) :=
            (Scheme.ΓSpecIso (CommRingCat.of R)).inv gi
          (lift g v ≫ γ[T t, V a.dimension]).left.appTop x = gi' * v.left.appTop x) ∧
        (∀ p : AffineSpace (ULift.{u} (Fin a.dimension)) S,
          p ∈ Set.range a.openTorsor.eps.left ↔
            ∀ i : ULift.{u} (Fin t), ∃ j : ULift.{u} (Fin m),
              p ∈ (AffineSpace (ULift.{u} (Fin a.dimension)) S).basicOpen
                (AffineSpace.coord S (coords.symm (i, j)))) ∧
        (∀ (R : Type u) [CommRing R] [Algebra K R]
            (w : (Spec (CommRingCat.of R)).asOver S ⟶ a.openTorsor.E)
            (i : ULift.{u} (Fin t)),
          let base := ((Spec (CommRingCat.of R)).asOver S).hom
          let f := MvPolynomial.eval₂Hom
            (base.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom)
            (fun j : ULift.{u} (Fin m) =>
              (w ≫ a.openTorsor.eps).left.appTop (AffineSpace.coord S (coords.symm (i, j))))
          ∃ hf : (HomogeneousIdeal.irrelevant A).toIdeal.map f = ⊤,
            (w ≫ a.openTorsor.π ≫ e.hom ≫ Pi.π factors i).left =
              Proj.fromOfGlobalSections A f hf) ∧
        (∀ i : ULift.{u} (Fin t),
          let split := (splitTorusOverSpecIso K (ULift.{u} (Fin t))).symm
          let E := stackFiniteLocallyFree_pullback classifying.left
            (torusCharacterLine split (Finsupp.single i 1))
          let idB : (hB a.quotient.hom).X.toSchPseudofunctor.CoGrothendieck :=
            ⟨a.quotient.left, ⟨⟨𝟙 a.quotient.left⟩⟩⟩
          Nonempty ((E.pullback idB).obj ≅
            (Scheme.Modules.pullback (e.hom ≫ Pi.π factors i).left).obj (Proj.twistingSheaf A 1))) := by
  intro A P factors
  obtain ⟨a, e, coords, hdim, hact, hrange, hproj⟩ := exists_edidinGrahamStandardPair K t m
  letI := a.action
  have : IsAffine (T t).left :=
    inferInstanceAs (IsAffine (DiagonalizableGroup.groupScheme K
      (SplitTorus.characterGroup (ULift.{u} (Fin t)))).X.left)
  obtain ⟨classifying, hclass⟩ := torsor_classifyingMap_exists (T t) a.quotient a.torsorObject
  refine ⟨a, classifying, hclass, e, coords, hdim, hact, hrange, hproj, fun i => ?_⟩
  obtain ⟨b, hb, D, ⟨e₁⟩⟩ := torusCharacterLine_classified
    (splitTorusOverSpecIso K (ULift.{u} (Fin t))).symm (Finsupp.single i 1) a.torsorObject
    ((classifying.left.app ⟨op a.quotient.left⟩).toFunctor.obj ⟨⟨𝟙 a.quotient.left⟩⟩) hclass
  have hfin : Finite (ULift.{u} (Fin t)) := inferInstance
  have haff : IsAffineHom (SplitTorus.groupScheme K (ULift.{u} (Fin t))).X.hom :=
    inferInstance
  obtain ⟨e₂⟩ := @cocycleLine_iso_twist K _ (ULift.{u} (Fin t)) (ULift.{u} (Fin m)) hfin i haff
    a.quotient a.openTorsor.E (V a.dimension) a.openTorsor.act a.action a.openTorsor.π
    a.openTorsor.isTorsor a.openTorsor.eps a.openTorsor.isEquivariant
    (fun j => AffineSpace.coord S (coords.symm (i, j))) (fun j R _ _ g v => hact R g v i j)
    (fun w => (hrange _).mp ⟨w, rfl⟩ i) b hb D (e.hom ≫ Pi.π factors i).left
    (fun R _ _ w => hproj R w i)
  exact ⟨e₁ ≪≫ e₂⟩

end HodgeAtoms.Stack
