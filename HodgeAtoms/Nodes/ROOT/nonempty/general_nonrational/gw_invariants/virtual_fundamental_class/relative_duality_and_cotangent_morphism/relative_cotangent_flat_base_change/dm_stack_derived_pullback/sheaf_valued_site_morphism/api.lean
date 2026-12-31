module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u

public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w

namespace HodgeAtoms.Stack

/-- The inverse of the representable inverse-image isomorphism is the composite of
the inverse Yoneda-extension comparison, the Yoneda comparison, and the image of
the sheafification unit. -/
theorem inverse_image_sheafified_representable_inv
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    (c : C) :
    (inverse_image_sheafified_representable J K u h_sieve c).inv =
      let L0 := uliftYoneda.{w}.leftKanExtension u
      ((Presheaf.isExtensionAlongULiftYoneda.{w} u).app c).inv ≫
        (L0.mapIso ((uliftYonedaIsoYoneda.{w, w} (C := C)).app c)).hom ≫
        L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c)) := by
  simp only [inverse_image_sheafified_representable, Iso.trans_inv, Iso.symm_inv,
    asIso_hom, Category.assoc]

/-- The direct image of `f_u`, read as a presheaf, is the restricted Yoneda
functor of `u`: it sends a sheaf `G` to the presheaf of maps `u(c) ⟶ G`. -/
theorem f_u_R_comp_sheafToPresheaf
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (u : C ⥤ Sheaf K (Type w))
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) u]
    [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))] :
    Nonempty ((f_u J K u h_sieve).R ⋙ sheafToPresheaf J (Type w) ≅
      Presheaf.restrictedYoneda u) :=
  ⟨Iso.refl _⟩

end HodgeAtoms.Stack
