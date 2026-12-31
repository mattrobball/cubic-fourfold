module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic

/-!
# The holomorphic section sheaf in its earlier form

`HodgeAtoms.holomorphicSectionSheaf` is built on the library's sheaf of holomorphic sections
`TauCeti.holomorphicSectionSheaf`. This file states the form it had before: over each open `U`
its sections are exactly the order-`ω` `ContMDiffSection`s of the restriction of the bundle to
`U`, restriction is restriction of functions, and addition and the action of `O_M` are pointwise.
-/

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped ContDiff Manifold Bundle

namespace HodgeAtoms

/-- The sections of `holomorphicSectionSheaf` over `U` correspond, compatibly with evaluation,
to the order-`ω` `ContMDiffSection`s of the pullback of the bundle to `U`; restriction is
restriction of functions; addition and the `O_M`-action are pointwise. -/
@[blueprint "holomorphic_section_sheaf_bridge"]
theorem holomorphicSectionSheaf_bridge
    (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Fin d → ℂ) M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M]
    [T2Space M] [SecondCountableTopology M]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (ι : Type) (Z : VectorBundleCore ℂ M F ι)
    [ContMDiffVectorBundle ω F Z.Fiber 𝓘(ℂ, Fin d → ℂ)] :
    let S := holomorphicSectionSheaf d M F ι Z
    let ev : ∀ {U : Opens M}, S.val.obj (op U) → (x : U) → Z.Fiber x :=
      fun s => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) F Z.Fiber s
    (∀ U : Opens M,
      let incl : ContMDiffMap 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) U M ω :=
        ⟨Subtype.val, contMDiff_subtype_val⟩
      letI : ContMDiffVectorBundle ω F (⇑incl *ᵖ Z.Fiber) 𝓘(ℂ, Fin d → ℂ) :=
        ContMDiffVectorBundle.pullback F Z.Fiber _ incl
      ∃ e : S.val.obj (op U) ≃ ContMDiffSection 𝓘(ℂ, Fin d → ℂ) F ω (⇑incl *ᵖ Z.Fiber),
        ∀ s x, e s x = ev s x) ∧
    (∀ (U V : Opens M) (h : V ⟶ U) (s : S.val.obj (op U)) (x : V),
      ev (S.val.presheaf.map h.op s) x = ev s (Opens.inclusion (leOfHom h) x)) ∧
    (∀ (U : Opens M) (s t : S.val.obj (op U)) (x : U), ev (s + t) x = ev s x + ev t x) ∧
    (∀ (U : Opens M) (f : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M).obj.obj (op U))
      (s : S.val.obj (op U)) (x : U),
      ev ((show ((sheafCompose (Opens.grothendieckTopology M) (forget₂ CommRingCat RingCat)).obj
        (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) M)).obj.obj (op U) from f) • s) x =
        f x • ev s x) := by
  intro S ev
  refine ⟨fun U => ?_, fun U V h s x => ?_, fun U s t x => ?_, fun U f s x => ?_⟩
  · intro incl
    let _ : ContMDiffVectorBundle ω F (⇑incl *ᵖ Z.Fiber) 𝓘(ℂ, Fin d → ℂ) :=
      ContMDiffVectorBundle.pullback F Z.Fiber _ incl
    -- analyticity into the pullback total space is analyticity into the total space of `Z`
    have hpred (s : (x : U) → (⇑incl *ᵖ Z.Fiber) x) :
        ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω
            (fun x : U => TotalSpace.mk' F x (s x)) ↔
          ContMDiff 𝓘(ℂ, Fin d → ℂ) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ, F)) ω
            (fun x : U => TotalSpace.mk' F (E := Z.Fiber) (x : M) (s x)) := by
      refine forall_congr' fun x => ?_
      rw [contMDiffAt_section_iff, contMDiffAt_totalSpace_iff]
      exact (and_iff_right (contMDiff_subtype_val (I := 𝓘(ℂ, Fin d → ℂ)) (n := ω) x)).symm
    refine ⟨{ toFun := fun s => ⟨ev s, (hpred _).mpr
                (TauCeti.holomorphicSectionSheaf.contMDiff (I := 𝓘(ℂ, Fin d → ℂ)) s)⟩
              invFun := fun c => TauCeti.holomorphicSectionSheaf.ofContMDiff c
                ((hpred c).mp c.contMDiff)
              left_inv := fun s => TauCeti.holomorphicSectionSheaf.ext fun x =>
                TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x
              right_inv := fun c => ContMDiffSection.ext fun x => rfl }, fun s x => rfl⟩
  · exact TauCeti.holomorphicSectionSheaf.map_apply h.op s x
  · exact TauCeti.holomorphicSectionSheaf.add_apply s t x
  · exact TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ x

end HodgeAtoms
