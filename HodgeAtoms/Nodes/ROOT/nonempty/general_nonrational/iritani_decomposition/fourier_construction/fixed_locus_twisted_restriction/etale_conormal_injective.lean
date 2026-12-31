module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_maps
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_conormal_mono
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.unique_iso
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public section
open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- On smooth complex Cartesian charts the stack conormal differential
is injective over each object of the source chart site. -/
theorem bigJFixed_etale_conormal_injective {X F : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom X (schemeStack S))
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F) (i : StackInGroupoids.Hom F X)
    (hi : Stack.IsClosedImmersion i)
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX))
    (hc : IsDmCartesianChart c) [IsClosedImmersion c.schemeMap] [IsAffine c.target.U]
    [Smooth (schemeChartToBase c.target p)] [Smooth (c.schemeMap ≫ schemeChartToBase c.target p)]
    (T : c.site) :
    Function.Injective ((dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i p).val.app
      (op (c.inStack T))) := by
  let : c.target.U.Over S := ⟨schemeChartToBase c.target p⟩
  have : IsAffine c.source.U := isAffine_of_isAffineHom c.schemeMap
  obtain ⟨eC,heC,_⟩ := existsUnique_isDmConormalChartComparison hi c hc
  obtain ⟨eM,⟨_,hD⟩,_⟩ := dmConormalDifferential_chart p hi c hc (𝟙 S)
    (Category.comp_id (schemeChartToBase c.target p)) eC heC
  let k := dmChartMap c T
  have : Etale k := schemeChartToBase_etale c.source.chart T
  let d := (existsOrdinaryConormalDifferential (R := ℂ) c.schemeMap).exists.choose
  have : Smooth (c.target.U ↘ S) := inferInstanceAs (Smooth (schemeChartToBase c.target p))
  have : Smooth (c.schemeMap ≫ (c.target.U ↘ S)) :=
    inferInstanceAs (Smooth (c.schemeMap ≫ schemeChartToBase c.target p))
  have : Mono ((Scheme.Modules.pullback k).map d) := bigJFixed_ordinary_conormal_mono c.schemeMap k
  intro x y h
  apply Stacks.SheafOfModules.injective_app_of_mono eC.hom (op T)
  apply ULift.down_injective
  apply Stacks.SheafOfModules.injective_app_of_mono ((Scheme.Modules.pullback k).map d) (op ⊤)
  exact congrArg ULift.down ((hD T x).symm.trans
    ((congrArg (eM.hom.val.app (op T)) h).trans (hD T y)))

end HodgeAtoms
