module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_unit
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_tensor
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "P" => stackFiniteLocallyFree_pullback

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the induced bundle to the section recovers the original
bundle, also after twisting by a line constant along the section. -/
theorem bigJFixed_section_iso {k : Type u} [Field k] {A B C : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom A B} {q : StackInGroupoids.Hom A C}
    {j : StackInGroupoids.Hom B A}
    (r : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of k))))
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k))) C)
    (η : (show B.toSchPseudofunctor ⟶ B.toSchPseudofunctor from j.vcomp p) ≅
      Pseudofunctor.StrongTrans.id _)
    (θ : (show B.toSchPseudofunctor ⟶ C.toSchPseudofunctor from j.vcomp q) ≅ r.vcomp t)
    (L : StackFiniteLocallyFreeModule B) (N : StackFiniteLocallyFreeModule C)
    (hN : ∀ z, ∀ x : z.base, (N.pullback z).rank x = 1) :
    Nonempty (L.carrier ≅ (P j (P p L)).carrier) ∧
    Nonempty (L.carrier ≅ (P j (stackFiniteLocallyFree_tensor (P p L) (P q N))).carrier) := by
  let i : StackInGroupoids.Hom B B := Pseudofunctor.StrongTrans.id _
  let d : (P i L).carrier.val ≅ L.carrier.val := eqToIso
    (stackFiniteLocallyFree_pullback_carrier_val i L) ≪≫
      PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun {x y} f => by
        apply ModuleCat.hom_ext
        ext m
        exact congrArg (fun a => L.carrier.val.presheaf.map a.op m)
          (Pseudofunctor.CoGrothendieck.map_id_map f.unop))
  let di : (P i L).carrier ≅ L.carrier :=
    ⟨⟨d.hom⟩, ⟨d.inv⟩, SheafOfModules.hom_ext d.hom_inv_id, SheafOfModules.hom_ext d.inv_hom_id⟩
  obtain ⟨v⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso j p i η L
  let e := di.symm ≪≫ v.symm
  refine ⟨⟨e⟩, ?_⟩
  let S := Spec (CommRingCat.of k)
  let top : (schemeStack S).toSchPseudofunctor.CoGrothendieck := ⟨S, ⟨⟨𝟙 S⟩⟩⟩
  let μ : ∀ z : (schemeStack S).toSchPseudofunctor.CoGrothendieck, z ⟶ top :=
    fun z => ⟨z.fiber.down.as, ⟨(Category.comp_id _).symm⟩⟩
  have hμ {x y : (schemeStack S).toSchPseudofunctor.CoGrothendieck} (a : x ⟶ y) :
      a ≫ μ y = μ x := schemeStack_arrow_ext _ _ a.fiber.eq.symm
  obtain ⟨τ⟩ := nonempty_trivial_iso_of_rank_one_spec_field
    (N.pullback ((M t).obj top)) (hN ((M t).obj top))
  obtain ⟨u⟩ := stackFiniteLocallyFree_pullback_iso_unit_of_cocone (r.vcomp t) N
    ((M t).obj top) τ (fun x => (M t).map (μ ((M r).obj x))) (fun f => by
      rw [map_vcomp_map, ← Functor.map_comp, hμ])
  obtain ⟨w⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso j q (r.vcomp t) θ N
  obtain ⟨a⟩ := bigJFixed_tensor_unit (P j (P p L)) (P j (P q N)) (w ≪≫ u)
  obtain ⟨b⟩ := stackFiniteLocallyFree_pullback_tensor_carrierIso j (P p L) (P q N)
  exact ⟨e ≪≫ a ≪≫ b.symm⟩

end HodgeAtoms
