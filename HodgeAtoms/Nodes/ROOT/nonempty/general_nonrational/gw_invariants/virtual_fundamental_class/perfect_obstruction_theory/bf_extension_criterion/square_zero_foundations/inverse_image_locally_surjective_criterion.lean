module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Sectionwise criterion for local surjectivity of an inverse-image structure map.
Let `g` be a geometric morphism from `K`-sheaves on `D` to `J`-sheaves on `C` and
`a : g⁻¹ A → A'` a map of ring sheaves. Suppose every section `y` of `A'` over `U` is,
on a covering sieve of `U`, of the form `r_p(x)`: the image of a section `x` of `A` over
an object `V` of `C` under the ring map `A(V) → A'(U')` determined by `a` and a
section `p` of `g⁻¹ h_V` over `U'` (`cotangentPulledBackRingSections`). Then `a` is
locally surjective. -/
@[blueprint "inverse_image_structure_map_locally_surjective_criterion"]
theorem ringedInverseImage_isLocallySurjective_of_pulledBackSections
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}} {A' : Sheaf K CommRingCat.{w}}
    (a : (Sheaf.ringedInverseImage g).obj A ⟶ A')
    (_h : ∀ (U : D) (y : A'.obj.obj (op U)),
      ∃ S ∈ K U, ∀ ⦃U' : D⦄ (f : U' ⟶ U), S f →
        ∃ (V : C) (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U'))
          (x : A.obj.obj (op V)),
          cotangentPulledBackRingSections g a p x = A'.obj.map f.op y) :
    Sheaf.IsLocallySurjective a := by
  refine ⟨?_⟩
  intro U y
  obtain ⟨S, hS, hloc⟩ := _h U y
  apply K.superset_covering _ hS
  intro U' f hf
  obtain ⟨V, p, x, hx⟩ := hloc f hf
  refine ⟨cotangentPulledBackRingSections g (𝟙 _) p x, ?_⟩
  have hsq := cotangentPulledBackRingSections_square g (φ := 𝟙 A) (φ' := a)
    (a := 𝟙 _) (b := a) (by simp) (p := p)
  have hx2 := DFunLike.congr_fun hsq x
  simpa using hx2.trans hx

end HodgeAtoms.Stack
