module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.fibre
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.points.pullback_stalk
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.normal_space_comparison.dualFibre

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped AlgebraicGeometry Manifold ContDiff

namespace HodgeAtoms

/-- The regular function given by a section of the ideal sheaf of a closed immersion vanishes on
the closed subscheme. -/
theorem app_sheafι_ker_eq_zero {X Z : Scheme.{0}} (f : Z ⟶ X) [IsClosedImmersion f] (V : X.Opens)
    (s : Γ(f.ker.sheaf, V)) :
    f.app V (Scheme.Modules.Hom.app f.ker.sheafι V s) = 0 :=
  (Scheme.Hom.mem_ker_sections_iff f).mp (f.ker.sheafι_app_mem V s)

/-- A germ which vanishes on a closed subscheme is the germ of a section of its ideal sheaf. -/
theorem exists_ideal_section_germ_eq {X Z : Scheme.{0}} (f : Z ⟶ X) [IsClosedImmersion f] (z : Z)
    (α : X.presheaf.stalk (f z)) (hα : f.stalkMap z α = 0) :
    ∃ (V : X.Opens) (hz : z ∈ f ⁻¹ᵁ V) (s : Γ(f.ker.sheaf, V)),
      X.presheaf.germ V (f z) hz (Scheme.Modules.Hom.app f.ker.sheafι V s) = α := by
  obtain ⟨U, hU, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf α
  have h0 : Z.presheaf.germ (f ⁻¹ᵁ U) z hU (f.app U a) =
      Z.presheaf.germ (f ⁻¹ᵁ U) z hU 0 := by
    rw [map_zero]
    exact (Scheme.Hom.germ_stalkMap_apply f U z hU a).symm.trans hα
  obtain ⟨W, hzW, i₁, i₂, hW⟩ := Z.presheaf.germ_eq z hU hU _ _ h0
  obtain ⟨O, hO, hOW⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
  let V : X.Opens := U ⊓ ⟨O, hO⟩
  have hzO : f z ∈ O := by
    have : z ∈ f ⁻¹' O := hOW ▸ hzW
    exact this
  have hVW : f ⁻¹ᵁ V ≤ W := fun y hy => by
    have : y ∈ f ⁻¹' O := hy.2
    rw [hOW] at this
    exact this
  let j : V ⟶ U := homOfLE inf_le_left
  have hzero : f.app V (X.presheaf.map j.op a) = 0 := by
    have hn := ConcreteCategory.congr_hom (f.naturality j.op) a
    refine hn.trans ?_
    have hc : Z.presheaf.map (homOfLE hVW).op (Z.presheaf.map i₁.op (f.app U a)) =
        Z.presheaf.map (i₁.op ≫ (homOfLE hVW).op) (f.app U a) :=
      (ConcreteCategory.congr_hom (Z.presheaf.map_comp i₁.op (homOfLE hVW).op) (f.app U a)).symm
    have hc' : Z.presheaf.map (homOfLE hVW).op (Z.presheaf.map i₁.op (f.app U a)) = 0 := by
      rw [hW, map_zero, map_zero]
    exact hc.symm.trans hc'
  have hmem : X.presheaf.map j.op a ∈ f.ker.sections V :=
    (Scheme.Hom.mem_ker_sections_iff f).mpr hzero
  refine ⟨V, ⟨hU, hzO⟩, f.ker.sectionMk _ hmem, ?_⟩
  rw [Scheme.IdealSheafData.sheafι_app_sectionMk]
  exact TopCat.Presheaf.germ_res_apply X.presheaf j (f z) ⟨hU, hzO⟩ a

/-- The derivative along a tangent vector `v` of `X` at a point of a closed subvariety `Z`, on
functions vanishing on `Z`, is a functional on the stalk of the conormal sheaf of `Z`. -/
theorem exists_conormal_functional {X Z : Over (Spec (CommRingCat.of ℂ))} (i : Z ⟶ X) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsClosedImmersion i.left] {M : Z.left.Modules}
    (e : (Scheme.Modules.pullback i.left).obj i.left.ker.sheaf ≅ M) (z : ComplexPoint Z)
    (v : TangentSpace 𝓘(ℂ, Fin d → ℂ) (Point.map i z)) :
    ∃ δ : M.presheaf.stalk z.underlying →+ ℂ,
      (∀ (b : Z.left.presheaf.stalk z.underlying) m, δ (b • m) = z.stalkHom b * δ m) ∧
      ∀ (V : X.left.Opens) (hz : z.underlying ∈ i.left ⁻¹ᵁ V) (s : Γ(i.left.ker.sheaf, V)),
        δ (M.presheaf.germ (i.left ⁻¹ᵁ V) z.underlying hz
            (pullbackSection i.left i.left.ker.sheaf e V s)) =
          germDerivFun d (Point.map i z) v (X.left.presheaf.germ V (Point.map i z).underlying hz
            (Scheme.Modules.Hom.app i.left.ker.sheafι V s)) := by
  let x : X.left := i.left z.underlying
  let O : X.left.Modules := SheafOfModules.unit X.left.ringCatSheaf
  have hO : ∃ eU : O.presheaf.stalk x ≃ₗ[X.left.presheaf.stalk x] X.left.presheaf.stalk x,
      ∀ (U : X.left.Opens) (hx : x ∈ U) (s : Γ(O, U)),
        eU (O.presheaf.germ U x hx s) = X.left.presheaf.germ U x hx s :=
    exists_unitStalkLinearEquiv x
  obtain ⟨eU, heU⟩ := hO
  let inc : i.left.ker.sheaf ⟶ O := i.left.ker.sheafι
  let ρ : i.left.ker.sheaf.presheaf.stalk x →ₗ[X.left.presheaf.stalk x] X.left.presheaf.stalk x :=
    eU.toLinearMap.comp (Scheme.Modules.Hom.stalkₗ inc x)
  have hρ : ∀ (V : X.left.Opens) (hx : x ∈ V) (s : Γ(i.left.ker.sheaf, V)),
      ρ (i.left.ker.sheaf.presheaf.germ V x hx s) =
        X.left.presheaf.germ V x hx (Scheme.Modules.Hom.app i.left.ker.sheafι V s) :=
    fun V hx s => (congrArg eU (Scheme.Modules.Hom.stalkₗ_germ inc V x hx s)).trans (heU V hx _)
  have hev : ∀ g, (Point.map i z).stalkHom (ρ g) = 0 := by
    intro g
    obtain ⟨V, hV, s, rfl⟩ := i.left.ker.sheaf.presheaf.exists_germ_eq g
    rw [hρ]
    refine (evaluate_of_mem V _ (Point.map i z) hV).symm.trans ?_
    refine (Point.evaluate_map i V _ z).trans ?_
    rw [app_sheafι_ker_eq_zero i.left V s, evaluate_of_mem _ _ z hV, map_zero, map_zero]
  let D : X.left.presheaf.stalk (Point.map i z).underlying →+ ℂ :=
    AddMonoidHom.mk' (germDerivFun d (Point.map i z) v) (germDerivFun_add d (Point.map i z) v)
  have hsmul : ∀ (a : X.left.presheaf.stalk x) g,
      (D.comp ρ.toAddMonoidHom) (a • g) =
        z.stalkHom.hom (i.left.stalkMap z.underlying a) * (D.comp ρ.toAddMonoidHom) g := by
    intro a g
    have h1 : ρ (a • g) = a * ρ g := (ρ.map_smul a g).trans rfl
    have h2 : z.stalkHom.hom (i.left.stalkMap z.underlying a) = (Point.map i z).stalkHom a := by
      obtain ⟨U, hU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.left.presheaf a
      refine (congrArg z.stalkHom
        (Scheme.Hom.germ_stalkMap_apply i.left U z.underlying hU s)).trans ?_
      exact (evaluate_of_mem (i.left ⁻¹ᵁ U) (i.left.app U s) z hU).symm.trans
        ((Point.evaluate_map i U s z).symm.trans (evaluate_of_mem U s (Point.map i z) hU))
    refine (congrArg (germDerivFun d (Point.map i z) v) h1).trans ?_
    refine (germDerivFun_mul d (Point.map i z) v a (ρ g)).trans ?_
    change (Point.map i z).stalkHom a * germDerivFun d (Point.map i z) v (ρ g) +
      (Point.map i z).stalkHom (ρ g) * germDerivFun d (Point.map i z) v a = _
    rw [hev, zero_mul, add_zero, h2]
    rfl
  obtain ⟨δ, hδ1, hδ2⟩ := exists_functional_of_pullback i.left i.left.ker.sheaf e z.underlying
    z.stalkHom.hom (D.comp ρ.toAddMonoidHom) hsmul
  exact ⟨δ, hδ1, fun V hz s => (hδ2 V hz s).trans (congrArg D (hρ V hz s))⟩

end HodgeAtoms
