module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.pullback_tensorPow_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_linearization
import HodgeAtoms.Nodes.Concepts.RelativeGitChamber.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open scoped MonObj

namespace HodgeAtoms

/-- A section of the line bundle of a chamber which the linearization multiplies by a function is
multiplied by the same function as a section of the first tensor power, in the untwisted
linearization. -/
@[blueprint "HodgeAtoms.RelativeGitChamber.weight_tensorPow_one"]
theorem RelativeGitChamber.weight_tensorPow_one {S X Y : Scheme.{0}} {x : X ⟶ S} {y : Y ⟶ S}
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk x)]
    [ModObj (splitTorusOver S (Fin 1)).X (Over.mk y)] {p : Over.mk x ⟶ Over.mk y}
    (chamber : RelativeGitChamber x y p) (U : X.Opens) (z : Γ(chamber.lineBundle.obj, U)) :
    let G := (splitTorusOver S (Fin 1)).X
    let P : Scheme.{0} := (G ⊗ Over.mk x).left
    let a : P ⟶ X := (Over.forget _).map (ModObj.smul (M := G) (X := Over.mk x))
    let q : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
    ∀ (c : Γ(P, q ⁻¹ᵁ U)) (hpre : q ⁻¹ᵁ U ≤ a ⁻¹ᵁ U),
      chamber.linearization.pullbackIso.hom.app (q ⁻¹ᵁ U)
          (a.pullbackSectionsLE chamber.lineBundle.obj U (q ⁻¹ᵁ U) hpre z) =
        c • q.pullbackSections chamber.lineBundle.obj U z →
      let u : Γ(TauCeti.tensorPow chamber.lineBundle.obj 1, U) :=
        tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0)
          (U := U) (1 : Γ(X, U)) z
      (chamber.characterTwist 0 1).pullbackIso.hom.app (q ⁻¹ᵁ U)
          (a.pullbackSectionsLE (TauCeti.tensorPow chamber.lineBundle.obj 1) U (q ⁻¹ᵁ U) hpre u) =
        c • q.pullbackSections (TauCeti.tensorPow chamber.lineBundle.obj 1) U u := by
  intro G P a q c hpre hz u
  have hu : u = tmulRight chamber.lineBundle.obj
      (L := TauCeti.tensorPow chamber.lineBundle.obj 0) (U := U) (1 : Γ(X, U)) z := rfl
  have hcmp {T : Scheme.{0}} (g : T ⟶ X) :
      pullbackTensorPowComparison g chamber.lineBundle.obj 1 = ((pullback g).mapTensorPowIso chamber.lineBundle.obj 1).hom := by
    rw [pullbackTensorPowComparison_succ, pullbackTensorPowComparison_zero,
      Functor.mapTensorPowIso_succ_hom, Functor.mapTensorPowIso_zero]
    simp only [Iso.symm_hom, Functor.Monoidal.εIso_inv]
  rw [hu]
  have ha := tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_tmulRight a chamber.lineBundle.obj _
    chamber.linearization.pullbackIso.hom U (q ⁻¹ᵁ U) hpre z
  have hq := tensorPowMap_mapTensorPowIso_app_pullbackSectionsLE_tmulRight q chamber.lineBundle.obj _
    (𝟙 ((pullback q).obj chamber.lineBundle.obj)) U (q ⁻¹ᵁ U) le_rfl z
  rw [TauCeti.tensorPowMap_id, ← hcmp] at hq
  rw [← hcmp] at ha
  have hq' : (pullbackTensorPowComparison q chamber.lineBundle.obj 1).app (q ⁻¹ᵁ U)
      (q.pullbackSections (TauCeti.tensorPow chamber.lineBundle.obj 1) U
        (tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0) (U := U) (1 : Γ(X, U)) z)) =
      tmulRight ((pullback q).obj chamber.lineBundle.obj) (L := TauCeti.tensorPow ((pullback q).obj chamber.lineBundle.obj) 0)
        (U := q ⁻¹ᵁ U) (1 : Γ(P, q ⁻¹ᵁ U)) (q.pullbackSections chamber.lineBundle.obj U z) := by
    rw [← Scheme.Hom.pullbackSectionsLE_self, ← Scheme.Hom.pullbackSectionsLE_self]
    simpa only [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using hq
  have hspec := chamber.characterTwist_spec 0 1 (q ⁻¹ᵁ U)
    (a.pullbackSectionsLE (TauCeti.tensorPow chamber.lineBundle.obj 1) U (q ⁻¹ᵁ U) hpre
      (tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0) (U := U) (1 : Γ(X, U)) z))
  have key : (pullbackTensorPowComparison q chamber.lineBundle.obj 1).app (q ⁻¹ᵁ U)
      ((chamber.characterTwist 0 1).pullbackIso.hom.app (q ⁻¹ᵁ U)
        (a.pullbackSectionsLE (TauCeti.tensorPow chamber.lineBundle.obj 1) U (q ⁻¹ᵁ U) hpre
      (tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0) (U := U) (1 : Γ(X, U)) z))) =
      (pullbackTensorPowComparison q chamber.lineBundle.obj 1).app (q ⁻¹ᵁ U)
        (c • q.pullbackSections (TauCeti.tensorPow chamber.lineBundle.obj 1) U
          (tmulRight chamber.lineBundle.obj (L := TauCeti.tensorPow chamber.lineBundle.obj 0) (U := U) (1 : Γ(X, U)) z)) := by
    refine hspec.trans ?_
    have h0 : ∀ R : Type, ∀ [CommRing R], (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-(((1 : ℕ) : ℤ) * 0))))
        (1 : R) : MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))) = 1 := by
      intro R _
      simp [MonoidAlgebra.one_def]
    have htr : ∀ {Z W : Scheme.{0}} (h : Z = W), (h.symm ▸ (1 : Γ(W, ⊤)) : Γ(Z, ⊤)) = 1 := by
      intro Z W h
      subst h
      rfl
    dsimp only
    rw [h0, map_one, htr, map_one, map_one, one_smul]
    refine ha.trans ?_
    refine (congrArg (tmulRight ((pullback q).obj chamber.lineBundle.obj)
      (L := TauCeti.tensorPow ((pullback q).obj chamber.lineBundle.obj) 0) (U := q ⁻¹ᵁ U)
      (1 : Γ(P, q ⁻¹ᵁ U))) hz).trans ?_
    rw [_root_.map_smul, Scheme.Modules.Hom.app_smul, hq']
    exact TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
      (TauCeti.SplitTorus.characterGroup (Fin 1))
  rw [hcmp q] at key
  have hinj := congrArg
    (fun t => (((pullback q).mapTensorPowIso chamber.lineBundle.obj 1).inv.app (q ⁻¹ᵁ U)) t) key
  simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at hinj
  exact hinj

end HodgeAtoms
