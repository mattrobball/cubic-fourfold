module

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- Local exactness at an idempotent identifies the source of the differential
with the image of the complementary projector. -/
theorem complementImage_of_etaleCover {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {C M : DifferentialStackModules X} (d : C ⟶ M) (q : C ⟶ C) (p : M ⟶ M)
    (hComm : d ≫ p = q ≫ d) (hp : p ≫ p = p)
    (hCover : ∀ U : AffineEtaleChart X,
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ k : I, W k ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor U.object ∧
        (∀ k : I, ∀ s : C.val.obj (op (W k)), q.val.app (op (W k)) s = 0) ∧
        (∀ k : I, Function.Injective (d.val.app (op (W k)))) ∧
        (∀ k : I, ∀ t : M.val.obj (op (W k)), p.val.app (op (W k)) t = 0 →
          ∃ s : C.val.obj (op (W k)), d.val.app (op (W k)) s = t)) :
    q = 0 ∧ Mono d ∧ ∃ e : C ≅ image (𝟙 M - p), e.hom ≫ image.ι (𝟙 M - p) = d := by
  have hq : q = 0 := by
    refine affineEtale_moduleHom_ext hX q 0 fun U s => ?_
    obtain ⟨I, W, g, hcov, hzero, _, _⟩ := hCover U
    refine section_eq_of_etaleCover C W g hcov fun k => ?_
    have hn : C.val.map (g k).op (q.val.app (op U.object) s) =
        q.val.app (op (W k)) (C.val.map (g k).op s) :=
      (ConcreteCategory.congr_hom (q.val.naturality (g k).op) s).symm
    exact hn.trans ((hzero k (C.val.map (g k).op s)).trans
      (map_zero (C.val.map (g k).op).hom).symm)
  have hd : Mono d := by
    refine mono_of_etaleCover hX d fun U => ?_
    obtain ⟨I, W, g, hcov, _, hinj, _⟩ := hCover U
    exact ⟨I, W, g, hcov, hinj⟩
  refine ⟨hq, hd, ?_⟩
  let N := image (𝟙 M - p)
  let j : N ⟶ M := image.ι (𝟙 M - p)
  let b : M ⟶ N := factorThruImage (𝟙 M - p)
  have hbj : b ≫ j = 𝟙 M - p := image.fac _
  have hjp : j ≫ p = 0 := by
    rw [← cancel_epi b, ← Category.assoc, hbj, Preadditive.sub_comp, Category.id_comp,
      hp, sub_self, comp_zero]
  have hjb : j ≫ b = 𝟙 N := by
    rw [← cancel_mono j, Category.assoc, hbj, Preadditive.comp_sub, Category.comp_id,
      hjp, sub_zero, Category.id_comp]
  let f : C ⟶ N := d ≫ b
  have hf : f ≫ j = d := by
    rw [show f = d ≫ b from rfl, Category.assoc, hbj, Preadditive.comp_sub,
      Category.comp_id, hComm, hq, zero_comp, sub_zero]
  have : Mono f := mono_of_mono_fac hf
  have : Epi f := by
    refine epi_of_etaleCover hX f fun U t => ?_
    obtain ⟨I, W, g, hcov, _, _, hlift⟩ := hCover U
    refine ⟨I, W, g, hcov, fun k => ?_⟩
    let V := op (W k)
    let x := N.val.map (g k).op t
    have hx : p.val.app V (j.val.app V x) = 0 := by
      exact congrArg (fun a : N ⟶ M => a.val.app V x) hjp
    obtain ⟨s, hs⟩ := hlift k (j.val.app V x) hx
    refine ⟨s, ?_⟩
    have hret : b.val.app V (j.val.app V x) = x := by
      exact congrArg (fun a : N ⟶ N => a.val.app V x) hjb
    exact (congrArg (fun y => b.val.app V y) hs).trans hret
  have : IsIso f := isIso_of_mono_of_epi f
  exact ⟨asIso f, hf⟩

end HodgeAtoms
