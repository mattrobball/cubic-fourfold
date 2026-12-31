module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme_cover_over
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme_fppf_separated

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Scheme-level separatedness of the pullback sections of a quasi-coherent module along an
fppf-covering family of scheme maps: two global sections of `f_A^* N` on `A` that have the same
image under every scheme-level restriction map of the family are equal. The restriction map is
TauCeti's `Scheme.Modules.bigSectionsRestrict` along the morphism of schemes over `Z` given
by the covering map. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_unique_scheme"]
theorem chartRealization_glueUnique_scheme {Z A : Scheme.{u}} {ι : Type*}
    (pA : A ⟶ Z) (T : ι → Scheme.{u}) (g : ∀ i, T i ⟶ A)
    (hcov : ∀ (T₀ : Scheme.{u}) (b : (T₀ ⟶ A)),
      (⨆ i, Presheaf.imageSieve (yoneda.map (g i)) b) ∈ Scheme.fppfTopology T₀)
    (pB : ∀ i, T i ⟶ Z) (hg : ∀ i, g i ≫ pA = pB i)
    (N : Z.Modules) :
    ∀ s₁ s₂ : ((Scheme.Modules.pullback pA).obj N).presheaf.obj (Opposite.op ⊤),
      (∀ i, Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk (pB i)) (V := Over.mk pA) (g i) (hg i)) s₁ =
        Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk (pB i)) (V := Over.mk pA) (g i) (hg i)) s₂) →
      s₁ = s₂ := by
  intro s₁ s₂ h
  have hmem := chartRealization_glueUniqueSchemeCoverOver pA T g hcov pB hg
  have hsep := chartRealization_glueUniqueSchemeFppfSeparated (Z := Z) N _ hmem
  have hsep' := Presieve.isSeparatedFor_iff_generate.mpr hsep
  refine hsep'.ext fun {Y} f hf => ?_
  obtain ⟨i⟩ := hf
  exact h i

end HodgeAtoms.Stack
