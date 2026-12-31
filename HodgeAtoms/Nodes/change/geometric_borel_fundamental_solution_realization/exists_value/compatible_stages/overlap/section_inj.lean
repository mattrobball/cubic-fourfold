module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)
local notation "T" t => Grp.X (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
local notation "BT" t => quotientStackOver (T t) (Over.mk (𝟙 S))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- A section of W over q arises from at most one pair consisting of a point of the second base and an identification of the pulled-back torsors. -/
theorem overlap_section_unique {t : ℕ} {v d : ℤ} (a c : EdidinGrahamStablePair (K := K) t v d)
    (W : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ c.pair.torsorObject.E ⟶ (Over.map a.pair.quotient.hom).obj W)
    (w : (Over.map a.pair.quotient.hom).obj W ⟶ c.pair.quotient)
    (hW : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := T t) (X := a.pair.torsorObject.E))
        (ModObj.smul (M := T t) (X := c.pair.torsorObject.E)) a.pair.torsorObject.π W cover)
    (hw : IsPullback cover (snd a.pair.torsorObject.E c.pair.torsorObject.E) w c.pair.torsorObject.π)
    {U : Scheme.{u}} (q : U ⟶ a.pair.quotient.left) :
    let A := a.pair.torsorObject
    let C := c.pair.torsorObject
    let b : Over.mk (q ≫ a.pair.quotient.hom) ⟶ a.pair.quotient := Over.homMk q rfl
    let I := Σ t' : Over.mk (q ≫ a.pair.quotient.hom) ⟶ c.pair.quotient,
      QuotientStackHom (QuotientStack.pullbackObj b A) (QuotientStack.pullbackObj t' C)
    let R := fun (z : I) (σ : Over.mk q ⟶ W) =>
      let φ := (z.2.u ≫ pullback.fst C.π z.1) ≫ 𝟙 C.E
      pullback.lift (pullback.fst A.π b).left φ.left
        ((pullback.fst A.π b).w.trans φ.w.symm) ≫ cover.left =
        (pullback.snd A.π b).left ≫ σ.left
    ∀ (σ : Over.mk q ⟶ W) (z z' : I), R z σ → R z' σ → z = z' := by
  dsimp only
  intro σ z z' hz hz'
  rcases z with ⟨r, e⟩
  rcases z' with ⟨r', e'⟩
  let A := a.pair.torsorObject
  let C := c.pair.torsorObject
  let b : Over.mk (q ≫ a.pair.quotient.hom) ⟶ a.pair.quotient := Over.homMk q rfl
  letI := A.act
  letI := C.act
  let φ : pullback A.π b ⟶ C.E := (e.u ≫ pullback.fst C.π r) ≫ 𝟙 C.E
  let φ' : pullback A.π b ⟶ C.E := (e'.u ≫ pullback.fst C.π r') ≫ 𝟙 C.E
  have hzOver : CartesianMonoidalCategory.lift (pullback.fst A.π b) φ ≫ cover =
      pullback.snd A.π b ≫ (Over.map a.pair.quotient.hom).map σ := by
    apply Over.OverMorphism.ext
    simpa [A, C, b, φ] using hz
  have hzOver' : CartesianMonoidalCategory.lift (pullback.fst A.π b) φ' ≫ cover =
      pullback.snd A.π b ≫ (Over.map a.pair.quotient.hom).map σ := by
    apply Over.OverMorphism.ext
    simpa [A, C, b, φ'] using hz'
  have hpb := ((isAlgebraicAssociatedBundle_iff
      (ModObj.smul (M := T t) (X := A.E))
      (ModObj.smul (M := T t) (X := C.E))
      A.π W cover).mp hW).1
  have hpair : CartesianMonoidalCategory.lift (pullback.fst A.π b) φ =
      CartesianMonoidalCategory.lift (pullback.fst A.π b) φ' := by
    apply hpb.hom_ext
    · exact hzOver.trans hzOver'.symm
    · simp
  have hφeq : φ = φ' := by
    simpa using congrArg (fun k => k ≫ snd A.E C.E) hpair
  have hcomp : e.u ≫ pullback.fst C.π r = e'.u ≫ pullback.fst C.π r' := by
    simpa [φ, φ'] using hφeq
  have he : e.u ≫ pullback.snd C.π r = pullback.snd A.π b := e.overT
  have he' : e'.u ≫ pullback.snd C.π r' = pullback.snd A.π b := e'.overT
  have hsA : pullback.snd A.π b ≫ r = pullback.snd A.π b ≫ r' := by
    have h1 : (e.u ≫ pullback.fst C.π r) ≫ C.π =
        (e'.u ≫ pullback.fst C.π r') ≫ C.π := by rw [hcomp]
    have hL : (e.u ≫ pullback.fst C.π r) ≫ C.π = pullback.snd A.π b ≫ r := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, he]
    have hR : (e'.u ≫ pullback.fst C.π r') ≫ C.π = pullback.snd A.π b ≫ r' := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, he']
    exact hL.symm.trans (h1.trans hR)
  haveI : Flat (pullback.snd A.π b).left :=
    (QuotientStack.pullback_isFppfGTorsor b A).1.isFlat
  haveI : Surjective (pullback.snd A.π b).left :=
    (QuotientStack.pullback_isFppfGTorsor b A).1.isSurjective
  haveI : Epi (pullback.snd A.π b).left :=
    Flat.epi_of_flat_of_surjective (pullback.snd A.π b).left
  have ht_left : r.left = r'.left :=
    (cancel_epi (pullback.snd A.π b).left).mp (congrArg CommaMorphism.left hsA)
  have ht : r = r' := Over.OverMorphism.ext ht_left
  subst r'
  have hu : e = e' := by
    have h_under : e.u = e'.u := by
      apply pullback.hom_ext
      · exact hcomp
      · exact he.trans he'.symm
    cases e with
    | mk u_e overT_e isIso_e equivariant_e commutes_e =>
      cases e' with
      | mk u_e' overT_e' isIso_e' equivariant_e' commutes_e' =>
        dsimp only at h_under ⊢
        subst h_under
        congr
  rw [hu]

end HodgeAtoms.Stack
