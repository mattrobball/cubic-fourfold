module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedTwoMorphism_underlying
import TauCeti.CategoryTheory.Adjunction.Mates

public section
open CategoryTheory
open CategoryTheory.Sheaf.RingedToposMorphism

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Direct images agreeing on a fully faithful family of tests give an isomorphism
of ringed geometric morphisms if the transposed structure maps agree there. -/
theorem markedChartRingedIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f g : Sheaf.RingedToposMorphism R S)
    {E : Type*} [Category* E] (P : Sheaf J (Type w) ⥤ E) [P.Full] [P.Faithful]
    (d : f.geometric.R ⋙ P ≅ g.geometric.R ⋙ P) :
    let U := sheafCompose J (forget CommRingCat.{w})
    let V := sheafCompose K (forget CommRingCat.{w})
    let a := f.geometric.adj.homEquiv (U.obj R) (V.obj S) (V.map f.structureMap)
    let b := g.geometric.adj.homEquiv (U.obj R) (V.obj S) (V.map g.structureMap)
    P.map a ≫ d.hom.app (V.obj S) = P.map b →
    ∃ s : Sheaf.RingedToposMorphism.Iso f g,
      ∀ M, P.map (s.toGeometricIso.beta.hom.app M) = d.hom.app M := by
  intro U V a b h
  let H := (CategoryTheory.Functor.whiskeringRight (Sheaf K (Type w)) _ _).obj P
  let β : f.geometric.R ≅ g.geometric.R := H.preimageIso d
  have hd (M) : P.map (β.hom.app M) = d.hom.app M := by
    have he : H.map β.hom = d.hom := by simp [β]
    exact NatTrans.congr_app he M
  let i := (conjugateIsoEquiv f.geometric.adj g.geometric.adj).symm β
  let s : GeometricMorphism.Iso f.geometric g.geometric := geometricIsoFromInverseImage i.symm
  have hs : s.beta = β := by
    rw [show s.beta = _ from (geometricIsoFromInverseImage_projections
      (f := f.geometric) (g := g.geometric) i.symm).2]
    exact (conjugateIsoEquiv f.geometric.adj g.geometric.adj).apply_symm_apply β
  refine ⟨⟨s,?_⟩,fun M => ?_⟩
  · have hb : b ≫ β.inv.app (V.obj S) = a := by
      apply (cancel_mono (β.hom.app (V.obj S))).mp
      rw [Category.assoc, β.inv_hom_id_app, Category.comp_id]
      apply P.map_injective
      rw [P.map_comp, hd, h]
    have hi : i.inv.app (U.obj R) ≫ V.map g.structureMap = V.map f.structureMap := by
      apply (f.geometric.adj.homEquiv _ _).injective
      rw [← Adjunction.homEquiv_conjugateEquiv g.geometric.adj f.geometric.adj]
      have hi' : conjugateEquiv g.geometric.adj f.geometric.adj i.inv = β.inv :=
        congrArg Iso.inv ((conjugateIsoEquiv f.geometric.adj g.geometric.adj).apply_symm_apply β)
      rw [hi']
      exact hb
    ext W x
    exact congrArg (fun k => k.hom.app W x) hi
  · change P.map (s.beta.hom.app M) = _
    rw [hs, hd]

end HodgeAtoms.Stack
