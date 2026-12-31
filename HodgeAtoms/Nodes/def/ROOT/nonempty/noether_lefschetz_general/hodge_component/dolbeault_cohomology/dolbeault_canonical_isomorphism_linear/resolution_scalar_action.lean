module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_top_sections_comparison
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.GroupTheory.Complement
public import TauCeti.Topology.Algebra.Module.FiniteDimension
import Mathlib.Algebra.Homology.Linear

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Limits
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The termwise scalar map on the terminal sections of the acyclic Dolbeault resolution:
for every `c : ℂ` there is a chain endomorphism of the terminal-sections Dolbeault
complex which is multiplication by `c` componentwise under the terminal-sections
comparison with the native smooth Dolbeault complex. -/
@[blueprint "dolbeault_canonical_isomorphism_linear.resolution_scalar_action"]
theorem dolbeaultResolution_scalar_action
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    [instΓ : (Sheaf.Γ (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat.{0}).Additive]
    (c : ℂ) :
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let eval := (sheafSections J AddCommGrpCat.{0}).obj (op (⊤ : Opens Y))
    let forgetScalars := forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0}
    letI : (sheafCompose J forgetScalars).PreservesZeroMorphisms := ⟨fun _ _ => by ext; rfl⟩
    let L := ((sheafCompose J forgetScalars).mapHomologicalComplex (ComplexShape.up ℕ)).obj
      (HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p)
    let eForms := (HodgeAtoms.dolbeaultTopSectionsComparison (E := Fin n → ℂ) Y p).choose
    let K := TauCeti.dolbeaultComplex (Fin n → ℂ) Y ℂ p
    let G := (eval.mapHomologicalComplex (ComplexShape.up ℕ)).obj L
    ∃ b : G ⟶ G,
      ∀ (r : ℕ) (y : G.X r),
        eForms.hom.f r (b.f r y) = (c • (show K.X r from eForms.hom.f r y) : K.X r) := by
  intro J eval forgetScalars L eForms K G
  let F := forgetScalars.mapHomologicalComplex (ComplexShape.up ℕ)
  let m : F.obj K ⟶ F.obj K := F.map (c • 𝟙 K)
  refine ⟨eForms.hom ≫ m ≫ eForms.inv, ?_⟩
  intro r y
  have hcancel : ∀ z : (F.obj K).X r, eForms.hom.f r (eForms.inv.f r z) = z := by
    intro z
    have h := HomologicalComplex.congr_hom eForms.inv_hom_id r
    have hz := ConcreteCategory.congr_hom h z
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f,
      AddCommGrpCat.comp_apply, AddCommGrpCat.id_apply] using hz
  simp only [HomologicalComplex.comp_f, AddCommGrpCat.comp_apply, hcancel]
  simp only [m, F, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.smul_f_apply, HomologicalComplex.id_f, forgetScalars,
    ModuleCat.forget₂_map, ModuleCat.hom_smul, ModuleCat.hom_id]
  rfl

end HodgeAtoms
