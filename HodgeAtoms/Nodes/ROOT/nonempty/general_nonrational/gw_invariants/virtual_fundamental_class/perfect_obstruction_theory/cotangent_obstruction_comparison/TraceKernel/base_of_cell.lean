module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public section
open CategoryTheory CategoryTheory.Sheaf
open CategoryTheory.Sheaf.RingedToposMorphism
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false in
/-- The base-ring equation for a chart lift follows from the commuting
square of inverse-image comparisons on the underlying base ring. -/
theorem traceKernel_base_of_cell
    {B Y X X' U W : Type w} [SmallCategory B] [SmallCategory Y]
    [SmallCategory X] [SmallCategory X'] [SmallCategory U] [SmallCategory W]
    {JB : GrothendieckTopology B} {JY : GrothendieckTopology Y}
    {JX : GrothendieckTopology X} {JX' : GrothendieckTopology X'}
    {JU : GrothendieckTopology U} {JW : GrothendieckTopology W}
    {R : Sheaf JB CommRingCat.{w}} {S : Sheaf JY CommRingCat.{w}}
    {A : Sheaf JX CommRingCat.{w}} {A' : Sheaf JX' CommRingCat.{w}}
    {T : Sheaf JU CommRingCat.{w}} {T' : Sheaf JW CommRingCat.{w}}
    (p : RingedToposMorphism R S) (F : RingedToposMorphism S A)
    (j : RingedToposMorphism A' A) (h : RingedToposMorphism R A')
    (V : RingedToposMorphism A T) (V' : RingedToposMorphism A' T')
    (c : RingedToposMorphism T' T) (l : RingedToposMorphism S T')
    (e : RingedToposMorphism.Iso (p.comp F) (h.comp j))
    (γ : RingedToposMorphism.Iso (j.comp V) (V'.comp c))
    (τ : RingedToposMorphism.Iso (F.comp V) (l.comp c))
    (θ : RingedToposMorphism.Iso (p.comp l) (h.comp V')) :
    let R₀ := (sheafCompose JB (forget CommRingCat.{w})).obj R
    V.geometric.L.map (e.toGeometricIso.alpha.hom.app R₀) ≫
        γ.toGeometricIso.alpha.hom.app (h.geometric.L.obj R₀) =
      τ.toGeometricIso.alpha.hom.app (p.geometric.L.obj R₀) ≫
        c.geometric.L.map (θ.toGeometricIso.alpha.hom.app R₀) →
    let H := ringedInverseImage V.geometric
    H.map ((ringedInverseImage F.geometric).map p.structureMap) ≫
        (squareBaseRingMap F c l V τ).1 =
      H.map (squareBaseRingMap p j h F e).1 ≫ (squareBaseRingMap j c V' V γ).1 := by
  intro R₀ hc H
  let Q := sheafCompose JU (forget CommRingCat.{w})
  let P := sheafCompose JY (forget CommRingCat.{w})
  let P' := sheafCompose JX' (forget CommRingCat.{w})
  let L := sheafCompose JW (forget CommRingCat.{w})
  have ht := congrArg L.map (squareBaseRingMap p V' h l θ).2
  rw [Functor.map_comp, Functor.map_comp, squareBaseRingMap_forget] at ht
  have ht' : l.geometric.L.map (P.map p.structureMap) ≫ L.map l.structureMap =
      (θ.toGeometricIso.alpha.hom.app R₀ ≫ V'.geometric.L.map (P'.map h.structureMap)) ≫
        L.map V'.structureMap := ht
  apply Q.map_injective
  rw [Functor.map_comp, Functor.map_comp, squareBaseRingMap_forget, squareBaseRingMap_forget]
  have he := congrArg V.geometric.L.map (squareBaseRingMap_forget p j h F e)
  change V.geometric.L.map (F.geometric.L.map (P.map p.structureMap)) ≫
      τ.toGeometricIso.alpha.hom.app (P.obj S) ≫ c.geometric.L.map (L.map l.structureMap) =
    V.geometric.L.map ((sheafCompose JX (forget CommRingCat.{w})).map
      (squareBaseRingMap p j h F e).1) ≫
      γ.toGeometricIso.alpha.hom.app (P'.obj A') ≫ c.geometric.L.map (L.map V'.structureMap)
  rw [he, Functor.map_comp]
  have hτ := τ.toGeometricIso.alpha.hom.naturality (P.map p.structureMap)
  have hγ := γ.toGeometricIso.alpha.hom.naturality (P'.map h.structureMap)
  change V.geometric.L.map (F.geometric.L.map _) ≫ _ =
    _ ≫ c.geometric.L.map (l.geometric.L.map _) at hτ
  change V.geometric.L.map (j.geometric.L.map _) ≫ _ =
    _ ≫ c.geometric.L.map (V'.geometric.L.map _) at hγ
  rw [← Category.assoc, hτ, Category.assoc, ← Functor.map_comp, ht',
    Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  have hh := congrArg (fun k => k ≫ c.geometric.L.map (L.map V'.structureMap)) hγ
  simp only [Category.assoc] at hh
  refine Eq.trans ?_ (congrArg (fun k => V.geometric.L.map
    (e.toGeometricIso.alpha.hom.app R₀) ≫ k) hh.symm)
  have hh' := congrArg (fun k => k ≫ c.geometric.L.map
    (V'.geometric.L.map (P'.map h.structureMap)) ≫ c.geometric.L.map (L.map V'.structureMap)) hc.symm
  simp only [Category.assoc] at hh'
  exact hh'

end HodgeAtoms.Stack
