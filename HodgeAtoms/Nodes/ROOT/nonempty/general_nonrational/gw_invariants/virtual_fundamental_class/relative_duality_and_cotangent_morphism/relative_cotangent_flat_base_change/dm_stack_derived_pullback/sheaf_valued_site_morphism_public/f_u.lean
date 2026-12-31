module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.hom_presheaf_is_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.yoneda_extension_finite_limits
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Restrict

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


variable [HasBinaryProducts C] [HasPullbacks C]
variable [PreservesLimitsOfShape (Discrete WalkingPair) u]
variable [PreservesLimitsOfShape WalkingCospan u]

/-- The geometric morphism `f_u : Sh(D,K) → Sh(C,J)` induced by `u`. Direct image
sends `G` to the `J`-sheaf `c ↦ (u(c) ⟶ G)`; inverse image is
`sheafToPresheaf J ⋙ uliftYoneda.leftKanExtension u`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism", expose]
def f_u
    (h_sieve : ∀ (c : C) (S : Sieve c), S ∈ J c →
      Epi (Sigma.desc fun (i : Σ d : C, { a : d ⟶ c // S.arrows a }) => u.map i.2.1))
    [Epi (Sigma.desc fun c : C => terminal.from (u.obj c))] :
    GeometricMorphism J K :=
  let R0 : Sheaf K (Type w) ⥤ Cᵒᵖ ⥤ Type w :=
    Presheaf.restrictedYoneda u
  let R_J : Sheaf K (Type w) ⥤ Sheaf J (Type w) :=
    ObjectProperty.lift (Presheaf.IsSheaf J (A := Type w)) R0
      (fun G => private_decl% (HodgeAtoms.hom_presheaf_is_sheaf K J u h_sieve G))
  let L0 : (Cᵒᵖ ⥤ Type w) ⥤ Sheaf K (Type w) :=
    uliftYoneda.{w}.leftKanExtension u
  let L_J : Sheaf J (Type w) ⥤ Sheaf K (Type w) :=
    sheafToPresheaf J (Type w) ⋙ L0
  let R' : Sheaf K (Type w) ⥤ Cᵒᵖ ⥤ Type w :=
    Presheaf.restrictedULiftYoneda.{w} u
  let adj0 : L0 ⊣ R' :=
    Presheaf.restrictedULiftYonedaAdjunction (L := L0) (uliftYoneda.{w}.leftKanExtensionUnit u)
  let comm1 : sheafToPresheaf J (Type w) ⋙ L0 ≅ L_J ⋙ 𝟭 _ :=
    (rightUnitor L_J).symm
  let comm2 : 𝟭 _ ⋙ R' ≅ R_J ⋙ sheafToPresheaf J (Type w) :=
    (leftUnitor R').trans
      (isoWhiskerRight (uliftYonedaIsoYoneda.{w, w} (C := Sheaf K (Type w)))
        ((whiskeringLeft Cᵒᵖ (Sheaf K (Type w))ᵒᵖ (Type w)).obj u.op))
  haveI : PreservesFiniteLimits L0 := yoneda_extension_finite_limits (u := u)
  haveI : PreservesFiniteLimits (sheafToPresheaf J (Type w)) := inferInstance
  haveI : PreservesFiniteLimits L_J := inferInstance
  { L := L_J
    R := R_J
    adj := adj0.restrictFullyFaithful
      (fullyFaithfulSheafToPresheaf J (Type w))
      (FullyFaithful.id (Sheaf K (Type w)))
      comm1
      comm2 }


