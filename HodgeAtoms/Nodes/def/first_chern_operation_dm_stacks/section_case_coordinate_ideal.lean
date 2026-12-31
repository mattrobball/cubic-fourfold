module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.LocalEquation
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cap_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.surface_hodge_rank.ample_class_embedding_degree.positive_degree.integral_hyperplane_section.zero_scheme_eq_zero_ideal_sheaf

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On any trivializing open the coordinate germ generates the stalk of the zero ideal. -/
theorem zeroIdealSheaf_stalkIdeal_eq_span_coordinate {X : Scheme.{u}}
    (L : InvertibleSheaf X) (σ : Γ(L.obj, ⊤)) {V : X.Opens}
    (t : SheafOfModules.free (R := X.ringCatSheaf.over V) PUnit ≅ L.obj.over V)
    {x : X} (hx : x ∈ V) :
    (L.zeroIdealSheaf σ).stalkIdeal x =
      Ideal.span {X.presheaf.germ V x hx (Scheme.Modules.trivializationCoordinate L.obj t (𝟙 V)
        (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ))} := by
  let := HodgeAtoms.Chow.stacks_isInvertible_of_isInvertible L.obj L.property
  have hz : Stacks.Divisors.zeroScheme X L.obj σ = L.zeroIdealSheaf σ :=
    HodgeAtoms.zeroScheme_eq_zeroIdealSheaf L.obj L (Iso.refl _) σ
  obtain ⟨S, ⟨U, hU, rfl⟩, hxU, hle⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx V.isOpen
  let i : U ⟶ V := homOfLE hle
  let r := Scheme.Modules.trivializationCoordinate L.obj t (𝟙 V)
    (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ)
  have hc : Scheme.Modules.trivializationCoordinate L.obj t (i ≫ 𝟙 V)
      (L.obj.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op σ) = X.presheaf.map i.op r := by
    refine Eq.trans ?_ (Scheme.Modules.trivializationCoordinate_map L.obj t (𝟙 V) i
      (L.obj.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op σ))
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    congr 2
  have ha := Stacks.Divisors.zeroScheme_ideal_of_trivialization X L.obj σ ⟨U, hU⟩
    (Scheme.Modules.trivializationCoordinate L.obj t (i ≫ 𝟙 V)) _ hc
  rw [← hz, Scheme.IdealSheafData.stalkIdeal_eq_map _ ⟨U, hU⟩ x hxU, ha,
    Ideal.map_span, Set.image_singleton]
  exact congrArg (fun z : X.presheaf.stalk x => Ideal.span {z})
    (TopCat.Presheaf.germ_res_apply X.presheaf i x hxU r)

end HodgeAtoms.Stack
