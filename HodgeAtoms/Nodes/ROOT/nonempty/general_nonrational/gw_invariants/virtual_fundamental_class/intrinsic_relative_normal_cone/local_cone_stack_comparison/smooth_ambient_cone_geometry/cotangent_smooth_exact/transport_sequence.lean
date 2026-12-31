module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleConormal.SectionsClause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.conormal_exact

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f

/-- Isomorphisms of pullbacks along equal morphisms compose. -/
private theorem pullbackCongr_trans {X Y : Scheme.{u}} {f g k : X ⟶ Y} (h₁ : f = g) (h₂ : g = k)
    (A : Y.Modules) :
    (Scheme.Modules.pullbackCongr h₁).hom.app A ≫ (Scheme.Modules.pullbackCongr h₂).hom.app A =
      (Scheme.Modules.pullbackCongr (h₁.trans h₂)).hom.app A := by
  subst h₁ h₂
  simp [Scheme.Modules.pullbackCongr]

/-- Pulling back the identity pullback isomorphism along `f` gives the identity pullback isomorphism
of the pullback, up to the composition isomorphisms. -/
@[blueprint "cotangent_smooth_exact_pullback_unit"]
theorem pullback_map_pullbackId_inv {X Y : Scheme.{u}} (f : Y ⟶ X) (h : f ≫ 𝟙 X = 𝟙 Y ≫ f)
    (A : X.Modules) :
    (PB f).map ((Scheme.Modules.pullbackId X).inv.app A) ≫
        (Scheme.Modules.pullbackComp f (𝟙 X)).hom.app A ≫
          (Scheme.Modules.pullbackCongr h).hom.app A ≫
            (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app A =
      (Scheme.Modules.pullbackId Y).inv.app ((PB f).obj A) := by
  have h₁ : (PB f).map ((Scheme.Modules.pullbackId X).inv.app A) ≫
      (Scheme.Modules.pullbackComp f (𝟙 X)).hom.app A =
        (Scheme.Modules.pullbackCongr (Category.comp_id f).symm).hom.app A := by
    have h := Stacks.Conormal.pullback_map_pullbackId_inv_comp_pullbackComp_hom f A
    rw [← Category.assoc] at h
    exact ((Iso.comp_inv_eq
      ((Scheme.Modules.pullbackCongr (Category.comp_id f).symm).app A)).mp h).trans (Category.id_comp _)
  have h₂ : (Scheme.Modules.pullbackId Y).inv.app ((PB f).obj A) ≫
      (Scheme.Modules.pullbackComp (𝟙 Y) f).hom.app A =
        (Scheme.Modules.pullbackCongr (Category.id_comp f).symm).hom.app A := by
    have h := Stacks.Conormal.pullbackId_inv_comp_pullbackComp_id_hom f A
    rw [← Category.assoc] at h
    exact ((Iso.comp_inv_eq
      ((Scheme.Modules.pullbackCongr (Category.id_comp f).symm).app A)).mp h).trans (Category.id_comp _)
  rw [reassoc_of% h₁, reassoc_of% (pullbackCongr_trans (Category.comp_id f).symm h A), ← h₂,
    Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- A sequence `φ`, `ψ` of modules on `X`, with `ψ` starting from the pullback along the identity,
becomes short exact after pullback along `f` as soon as its two maps correspond to the maps of a short
exact sequence on `Y`. -/
@[blueprint "cotangent_smooth_exact_transport_sequence"]
theorem shortExact_pullback_of_squares {X Y : Scheme.{u}} (f : Y ⟶ X) (h : f ≫ 𝟙 X = 𝟙 Y ≫ f)
    {A B C : X.Modules} (φ : A ⟶ B) (ψ : (PB (𝟙 X)).obj B ⟶ C) {A' B' C' : Y.Modules}
    (α : A' ⟶ B') (θ : (PB (𝟙 Y)).obj B' ⟶ C')
    (hK : ∃ w : α ≫ (Scheme.Modules.pullbackId Y).inv.app B' ≫ θ = 0,
      (ShortComplex.mk α ((Scheme.Modules.pullbackId Y).inv.app B' ≫ θ) w).ShortExact)
    (i₁ : (PB f).obj A ≅ A') (i₂ : (PB f).obj B ≅ B') (i₃ : (PB f).obj C ≅ C')
    (c₁ : (PB f).map φ ≫ i₂.hom = i₁.hom ≫ α)
    (c₂ : (Scheme.Modules.pullbackComp f (𝟙 X)).inv.app B ≫ (PB f).map ψ ≫ i₃.hom =
      (Scheme.Modules.pullbackCongr h).hom.app B ≫
        (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app B ≫ (PB (𝟙 Y)).map i₂.hom ≫ θ) :
    ∃ w : (PB f).map φ ≫ (PB f).map ((Scheme.Modules.pullbackId X).inv.app B ≫ ψ) = 0,
      (ShortComplex.mk _ _ w).ShortExact := by
  obtain ⟨w, hK⟩ := hK
  have c₃ : (PB f).map ψ ≫ i₃.hom = (Scheme.Modules.pullbackComp f (𝟙 X)).hom.app B ≫
      (Scheme.Modules.pullbackCongr h).hom.app B ≫
        (Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app B ≫ (PB (𝟙 Y)).map i₂.hom ≫ θ := by
    rw [← c₂, Iso.hom_inv_id_app_assoc]
  have c₄ : (PB f).map ((Scheme.Modules.pullbackId X).inv.app B ≫ ψ) ≫ i₃.hom =
      i₂.hom ≫ (Scheme.Modules.pullbackId Y).inv.app B' ≫ θ := by
    have hn := (Scheme.Modules.pullbackId Y).inv.naturality i₂.hom
    have hu := congrArg (fun k => k ≫ (PB (𝟙 Y)).map i₂.hom ≫ θ) (pullback_map_pullbackId_inv f h B)
    simp only [Category.assoc] at hu
    rw [Functor.map_comp, Category.assoc, c₃]
    refine hu.trans ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (fun k => k ≫ θ) hn.symm
  exact HodgeAtoms.shortExact_exists_of_component_isos _ _ _ i₁.symm i₂.symm i₃.symm
    (by simp only [Iso.symm_hom]; rw [Iso.inv_comp_eq, ← Category.assoc, ← c₁, Category.assoc,
          Iso.hom_inv_id, Category.comp_id])
    (by simp only [Iso.symm_hom]; rw [Iso.inv_comp_eq, ← Category.assoc, ← c₄, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]) hK

end HodgeAtoms.Stack
