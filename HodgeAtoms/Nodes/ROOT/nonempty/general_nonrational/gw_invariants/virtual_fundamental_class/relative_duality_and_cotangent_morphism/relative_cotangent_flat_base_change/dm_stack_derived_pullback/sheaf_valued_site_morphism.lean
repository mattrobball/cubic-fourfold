module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism_public.f_u
public import Mathlib.CategoryTheory.Sites.LeftExact

/-!
# Geometric morphism induced by a covering-flat functor into a sheaf topos

Given `u : C ⥤ Sheaf K (Type w)` preserving binary products and pullbacks, sending
covering sieves to epimorphic coproduct comparisons, and jointly covering the
terminal sheaf, this file constructs the geometric morphism `f_u` whose direct
image is the Hom sheaf `c ↦ (u(c) ⟶ G)` and whose inverse image is the
restriction of the Yoneda extension of `u` to `J`-sheaves.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Functor

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (u : C ⥤ Sheaf K (Type w))

/-- The Yoneda extension of `u` sends the sheafification of the representable
`h_c` to `u(c)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.inverse_image_sheafified_representable"]
def inverse_image_sheafified_representable
    [HasPullbacks C] [PreservesLimitsOfShape WalkingCospan u]
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    (c : C) :
    (sheafToPresheaf J (Type w) ⋙ uliftYoneda.{w}.leftKanExtension u).obj
      ((presheafToSheaf J (Type w)).obj (yoneda.obj c)) ≅ u.obj c :=
  let L0 := uliftYoneda.{w}.leftKanExtension u
  let R' := Presheaf.restrictedULiftYoneda.{w} u
  let adj0 : L0 ⊣ R' :=
    Presheaf.restrictedULiftYonedaAdjunction (L := L0) (uliftYoneda.{w}.leftKanExtensionUnit u)
  let R0 : Sheaf K (Type w) ⥤ Cᵒᵖ ⥤ Type w :=
    Presheaf.restrictedYoneda u
  let R_J : Sheaf K (Type w) ⥤ Sheaf J (Type w) :=
    ObjectProperty.lift (Presheaf.IsSheaf J (A := Type w)) R0
      (fun G => HodgeAtoms.hom_presheaf_is_sheaf K J u h_sieve G)
  let isoR : R' ≅ R_J ⋙ sheafToPresheaf J (Type w) :=
    isoWhiskerRight (uliftYonedaIsoYoneda.{w, w} (C := Sheaf K (Type w)))
      ((whiskeringLeft Cᵒᵖ (Sheaf K (Type w))ᵒᵖ (Type w)).obj u.op)
  let adjHom : L0 ⊣ R_J ⋙ sheafToPresheaf J (Type w) := adj0.ofNatIsoRight isoR
  have : IsIso (L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c))) :=
    Adjunction.isIso_map_unit_of_isLeftAdjoint_comp (sheafificationAdjunction J (Type w)) adjHom
  (asIso (L0.map ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj c)))).symm ≪≫
    (L0.mapIso ((uliftYonedaIsoYoneda.{w, w} (C := C)).app c)).symm ≪≫
      (Presheaf.isExtensionAlongULiftYoneda.{w} u).app c

variable [HasBinaryProducts C] [HasPullbacks C]
variable [PreservesLimitsOfShape (Discrete WalkingPair) u]
variable [PreservesLimitsOfShape WalkingCospan u]


variable (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
    Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
variable [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))]

/-- Records the parent's independent-of-choices clause via Mathlib
`Adjunction.leftAdjointUniq`. -/
example
    {L' : Sheaf J (Type w) ⥤ Sheaf K (Type w)}
    (adj' : L' ⊣ (f_u J K u h_sieve).R) :
    L' ≅ (f_u J K u h_sieve).L :=
  Adjunction.leftAdjointUniq adj' (f_u J K u h_sieve).adj
