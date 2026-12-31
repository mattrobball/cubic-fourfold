module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.def.affine_good_quotient_gm.good_quotient_factorization.c.global_invariants

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- A `G`-invariant morphism `f : Y → Z` to an affine target factors uniquely through an affine
good quotient `q : Y → Q`, over the affine base `Spec R`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.induced_quotient_morphism"]
theorem lunaInducedQuotientMorphism
    (R : Type u) [CommRing R]
    (G : Over (Spec (CommRingCat.of R))) [GrpObj G]
    (Y Q Z : Over (Spec (CommRingCat.of R)))
    [IsAffine Y.left] [IsAffine Q.left] [IsAffine Z.left]
    (act : ModObj G Y) (q : Y ⟶ Q) (hq : act.smul ≫ q = snd G Y ≫ q)
    (hgood : affineGoodQuotient G Y Q act q hq)
    (f : Y ⟶ Z) (hf : act.smul ≫ f = snd G Y ≫ f) :
    ∃! g : Q ⟶ Z, q ≫ g = f := by
  have preimage_eq_appTop {X T : Scheme.{u}} [IsAffine X] [IsAffine T] (g : X ⟶ T) :
      Spec.preimage (X.isoSpec.inv ≫ g ≫ T.isoSpec.hom) = g.appTop := by
    rw [← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc, Spec.preimage_map]
  obtain ⟨hinj0, hfactor⟩ := goodQuotientGlobalInvariants G Y Q act q hq hgood
  obtain ⟨φ, hcomp0⟩ := hfactor Z f hf
  have hinj := hinj0
  have hcomp := hcomp0
  rw [← preimage_eq_appTop q.left] at hinj hcomp
  rw [← preimage_eq_appTop f.left] at hcomp
  have hφ : (Spec.preimage (Y.left.isoSpec.inv ≫ q.left ≫ Q.left.isoSpec.hom)).hom.comp φ.hom =
      (Spec.preimage (Y.left.isoSpec.inv ≫ f.left ≫ Z.left.isoSpec.hom)).hom :=
    congrArg CommRingCat.Hom.hom hcomp
  have e₁ : φ ≫ Spec.preimage (Y.left.isoSpec.inv ≫ q.left ≫ Q.left.isoSpec.hom) =
      Spec.preimage (Y.left.isoSpec.inv ≫ f.left ≫ Z.left.isoSpec.hom) := hcomp
  have e₂ : Spec.preimage (Z.left.isoSpec.inv ≫ Z.hom) ≫ φ =
      Spec.preimage (Q.left.isoSpec.inv ≫ Q.hom) := by
    ext1
    apply RingHom.ext
    intro x
    apply hinj
    have hbase : Spec.preimage (Z.left.isoSpec.inv ≫ Z.hom) ≫
          Spec.preimage (Y.left.isoSpec.inv ≫ f.left ≫ Z.left.isoSpec.hom) =
        Spec.preimage (Q.left.isoSpec.inv ≫ Q.hom) ≫
          Spec.preimage (Y.left.isoSpec.inv ≫ q.left ≫ Q.left.isoSpec.hom) := by
      rw [← Spec.preimage_comp, ← Spec.preimage_comp]
      simp [Category.assoc, f.w, q.w]
    have hx := congrArg (fun t : CommRingCat.of R ⟶ CommRingCat.of Γ(Y.left, ⊤) => t.hom x) hbase
    have hfx := congrArg (fun t : Γ(Z.left, ⊤) →+* Γ(Y.left, ⊤) => t ((Spec.preimage (Z.left.isoSpec.inv ≫ Z.hom)).hom x)) hφ
    simpa using hfx.trans hx
  have s₁ := congrArg Spec.map e₁
  have s₂ := congrArg Spec.map e₂
  simp only [Spec.map_comp, Spec.map_preimage] at s₁ s₂
  let gl : Q.left ⟶ Z.left := Q.left.isoSpec.hom ≫ Spec.map φ ≫ Z.left.isoSpec.inv
  have hgl : gl ≫ Z.hom = Q.hom := by
    change Q.left.isoSpec.hom ≫ (Spec.map φ ≫ Z.left.isoSpec.inv) ≫ Z.hom = Q.hom
    rw [Category.assoc, s₂, Iso.hom_inv_id_assoc]
  have hmain : q ≫ Over.homMk gl hgl = f := by
    ext1
    simp only [Over.comp_left, Over.homMk_left, gl]
    rw [← cancel_epi Y.left.isoSpec.inv, ← cancel_mono Z.left.isoSpec.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    simpa only [Category.assoc, Over.comp_left] using s₁
  refine ⟨Over.homMk gl hgl, hmain, ?_⟩
  intro g' hg'
  have hleft : q.left ≫ g'.left = f.left := by
    have h := congrArg Over.Hom.left hg'
    simpa only [Over.comp_left] using h
  have hφ' : g'.left.appTop ≫ q.left.appTop = f.left.appTop := by
    have h := congrArg (fun h : Y.left ⟶ Z.left => h.appTop) hleft
    simpa using h
  have hφeq : g'.left.appTop = φ := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    apply hinj0
    have h1 := congrArg (fun t : CommRingCat.of Γ(Z.left, ⊤) ⟶ CommRingCat.of Γ(Y.left, ⊤) => t.hom x) hφ'
    have h2 := congrArg (fun t : CommRingCat.of Γ(Z.left, ⊤) ⟶ CommRingCat.of Γ(Y.left, ⊤) => t.hom x) hcomp0
    simpa using h1.trans h2.symm
  have hgl_eq : gl = g'.left := by
    show Q.left.isoSpec.hom ≫ Spec.map φ ≫ Z.left.isoSpec.inv = g'.left
    rw [← hφeq, ← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  ext1
  simp only [Over.homMk_left]
  exact hgl_eq.symm

end HodgeAtoms
