module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relative_cech_atlas_point_paste

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option backward.isDefEq.respectTransparency false in
/-- Pasting atlas squares composes the induced maps on represented Čech nerves. -/
@[blueprint "relative_cech_atlas_source_paste"]
theorem relativeCechAtlasSource_paste
    {X Y Z : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (hY : IsAlgebraicStack Y) (hZ : IsAlgebraicStack Z)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (a : SmoothAtlas X.toSchPseudofunctor)
    (b : SmoothAtlas Y.toSchPseudofunctor)
    (d : SmoothAtlas Z.toSchPseudofunctor)
    {k : b.U ⟶ a.U} {l : d.U ⟶ b.U} {m : d.U ⟶ a.U}
    (e : SchemeMap k ≫ a.map ≅ b.map ≫ g)
    (f : SchemeMap l ≫ b.map ≅ d.map ≫ h)
    (r : SchemeMap m ≫ a.map ≅ d.map ≫ h ≫ g)
    (s : SchemeMap m ≅ SchemeMap l ≫ SchemeMap k)
    (hr : r =
      let s₁ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) s a.map
      let s₂ := Bicategory.associator (B := SchPseudofunctor.{u}) (SchemeMap l) (SchemeMap k) a.map
      let s₃ := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (SchemeMap l) e
      let s₄ := (Bicategory.associator (B := SchPseudofunctor.{u}) (SchemeMap l) b.map g).symm
      let s₅ := Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f g
      let s₆ := Bicategory.associator (B := SchPseudofunctor.{u}) d.map h g
      ((((s₁.trans s₂).trans s₃).trans s₄).trans s₅).trans s₆) :
    let idX := 𝟙 X.toSchPseudofunctor
    let idY := 𝟙 Y.toSchPseudofunctor
    let idZ := 𝟙 Z.toSchPseudofunctor
    let hx := stackIdentity_isRepresentable X
    let hy := stackIdentity_isRepresentable Y
    let hz := stackIdentity_isRepresentable Z
    let c₁ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
    let c₂ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
    let c₃ := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (h ≫ g)).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (h ≫ g)).symm
    relativeCechSquareSourceMap hX hZ idX idZ hx hz (h ≫ g) (h ≫ g)
        c₃ a d m r =
      relativeCechSquareSourceMap hY hZ idY idZ hy hz h h c₂ b d l f ≫
        relativeCechSquareSourceMap hX hY idX idY hx hy g g c₁ a b k e := by
  intro idX idY idZ hx hy hz c₁ c₂ c₃
  obtain ⟨q, hq⟩ := relativeCechSquareSourceMap_hasPoints hX hZ idX idZ hx hz
    (h ≫ g) (h ≫ g) c₃ a d m r
  obtain ⟨_, hp⟩ := relativeCechSquareSourceMap_hasPoints hX hY idX idY hx hy
    g g c₁ a b k e
  obtain ⟨_, hp'⟩ := relativeCechSquareSourceMap_hasPoints hY hZ idY idZ hy hz
    h h c₂ b d l f
  refine (relativeCechSquareHasPoints_unique hX hZ idX idZ hx hz
    (h ≫ g) (h ≫ g) c₃ a d m r (q₂ := q) hq ?_).1
  apply relativeCechSquareHasPoints_iff.mpr
  intro n W
  refine ⟨relativeCechSquareSourceHasPointsAtForStacks_iff.mpr ?_,
    (relativeCechSquareHasPoints_iff.mp hq n W).2⟩
  intro x
  have h₁ := relativeCechSquareSourceHasPointsAtForStacks_iff.mp
    (relativeCechSquareHasPoints_iff.mp hp n W).1
  have h₂ := relativeCechSquareSourceHasPointsAtForStacks_iff.mp
    (relativeCechSquareHasPoints_iff.mp hp' n W).1 x
  let p' := relativeCechSquareSourceMap hY hZ idY idZ hy hz h h c₂ b d l f
  obtain ⟨δ⟩ := h₁ ((p'.app n).hom.app W x)
  obtain ⟨ε⟩ := relativeCechAtlasPoint_paste.{u+1,u,u,u+1} e f r s hr
    (Fin (n.unop.len + 1)) ⟨W⟩ _ _ h₂
  exact ⟨δ ≪≫ ε⟩

end HodgeAtoms.Stack
