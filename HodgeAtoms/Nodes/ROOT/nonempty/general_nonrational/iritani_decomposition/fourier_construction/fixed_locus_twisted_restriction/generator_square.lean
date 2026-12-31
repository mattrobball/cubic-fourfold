module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

section

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


variable {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : Sheaf.RingedToposMorphism B B')

set_option quotPrecheck false

local notation "aug(" B "," P ")" =>
  (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).obj
    (PresheafCotangent.augmentedModule P)
local notation "gen(" B "," P "," V "," x ")" =>
  ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit.app
    (PresheafCotangent.augmentedModule P)).app (op V)
      (PresheafCotangent.generator P (op V) x)
local notation "dmap(" B "," f ")" =>
  (PresheafOfModules.sheafification (𝟙 (ringCatSheaf B).obj)).map
    f

/-- A square of generator values suffices to compare sheafified maps
even when the horizontal arrows change the coefficient ring. -/
theorem bigJFixed_generator_square
    {A₀ : Sheaf J CommRingCat.{w}} {A₀' : Sheaf K CommRingCat.{w}}
    (ρ : A₀ ⟶ B) (ρ' : A₀' ⟶ B')
    {P : Over (Under.mk φ.hom)} {P' : Over (Under.mk φ'.hom)}
    {Q : Over (Under.mk ρ.hom)} {Q' : Over (Under.mk ρ'.hom)}
    (ψ : P.left.right ⟶ Q.left.right) (ψ' : P'.left.right ⟶ Q'.left.right)
    (f : PresheafCotangent.augmentedModule P ⟶ PresheafCotangent.augmentedModule Q)
    (f' : PresheafCotangent.augmentedModule P' ⟶ PresheafCotangent.augmentedModule Q')
    (hf : ∀ V x, f.app V (PresheafCotangent.generator P V x) =
      PresheafCotangent.generator Q V (ψ.app V x))
    (hf' : ∀ U x, f'.app U (PresheafCotangent.generator P' U x) =
      PresheafCotangent.generator Q' U (ψ'.app U x))
    (k : aug(B,P) ⟶ (Sheaf.moduleDirectImage g).obj aug(B',P'))
    (l : aug(B,Q) ⟶ (Sheaf.moduleDirectImage g).obj aug(B',Q')) :
    let F := SheafOfModules.toSheaf (ringCatSheaf B') ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    ∀ (t : ∀ (V : C) (U : D),
        (g.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U) →
          P.left.right.obj (op V) → P'.left.right.obj (op U)),
    (∀ V U p x, evaluateDirectImageSection (F := F.obj aug(B',P')) g.geometric p
        (k.val.app (op V) (gen(B,P,V,x))) = gen(B',P',U,t V U p x)) →
    (∀ V U p x, evaluateDirectImageSection (F := F.obj aug(B',Q')) g.geometric p
        (l.val.app (op V) (gen(B,Q,V,ψ.app (op V) x))) =
          gen(B',Q',U,ψ'.app (op U) (t V U p x))) →
    dmap(B,f) ≫ l = k ≫ (Sheaf.moduleDirectImage g).map (dmap(B',f')) := by
  intro F t hk hl
  apply ((PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).homEquiv _ _).injective
  apply PresheafCotangent.augmentedModule_hom_ext P
  intro W x
  let V := W.unop
  apply evaluateDirectImageSection_ext (F := F.obj aug(B',Q')) (V := V) g.geometric
  intro U p
  change evaluateDirectImageSection (F := F.obj aug(B',Q')) g.geometric p
      (l.val.app (op V) ((dmap(B,f)).val.app (op V) (gen(B,P,V,x)))) =
    evaluateDirectImageSection (F := F.obj aug(B',Q')) g.geometric p
      (((Sheaf.moduleDirectImage g).map (dmap(B',f'))).val.app (op V)
        (k.val.app (op V) (gen(B,P,V,x))))
  have he : (dmap(B,f)).val.app (op V) (gen(B,P,V,x)) = gen(B,Q,V,ψ.app (op V) x) := by
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B).obj)).unit
    have h := congrArg (fun m => m.app (op V) (PresheafCotangent.generator P (op V) x))
      (η.naturality f)
    exact h.symm.trans (congrArg ((η.app (PresheafCotangent.augmentedModule Q)).app (op V))
      (hf (op V) x))
  rw [he, hl V U p x]
  refine Eq.trans ?_ (evaluateDirectImageSection_map g.geometric (F.map (dmap(B',f'))) p
    (k.val.app (op V) (gen(B,P,V,x)))).symm
  rw [hk V U p x]
  let y := t V U p x
  let η := (PresheafOfModules.sheafificationAdjunction (𝟙 (ringCatSheaf B').obj)).unit
  have h := congrArg (fun m => m.app (op U) (PresheafCotangent.generator P' (op U) y))
    (η.naturality f')
  exact (congrArg ((η.app (PresheafCotangent.augmentedModule Q')).app (op U))
    (hf' (op U) y)).symm.trans h

end
end HodgeAtoms.Stack
