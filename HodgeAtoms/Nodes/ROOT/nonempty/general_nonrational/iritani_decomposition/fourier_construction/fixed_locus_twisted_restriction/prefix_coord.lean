module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_structure_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor
local notation "ob(" A "," V ")" => (St A).obj V

/-- The acted universal curve point has the same curve coordinate and
its structural isomorphism is precomposed with the inverse base cell. -/
theorem bigJFixed_prefix_coord {M B C P : StackInGroupoids.{0}}
    {g p : St M ⟶ St B} (q : St C ⟶ St B)
    (ψ : g ≅ p) (a b : St P ⟶ St M) (hi : a.vcomp p = b.vcomp p)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z y : ob(P,V)) (hy : y = z)
    (v : ob(C,V)) (i : F(g,V).obj (F(b,V).obj z) ≅ F(q,V).obj v)
    (x : ob(twoFibreProductStack g q,V)) (h₁ : x.fst = F(a,V).obj y) (h₂ : x.snd = v)
    (h₃ : F(p,V).obj (F(a,V).obj y) = F(p,V).obj (F(b,V).obj z))
    (h : eqToHom (congrArg F(g,V).obj h₁.symm) ≫ x.iso.hom ≫ eqToHom (congrArg F(q,V).obj h₂) =
      cellAt ψ.hom V (F(a,V).obj y) ≫ eqToHom h₃ ≫ cellAt ψ.inv V (F(b,V).obj z) ≫ i.hom) :
    let u := whiskerLeftIso b ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso a ψ.symm
    ∃ j : F(g,V).obj (F(a,V).obj z) ≅ F(q,V).obj v,
      x = ⟨F(a,V).obj z,v,j⟩ ∧ j.hom = cellAt u.inv V z ≫ i.hom := by
  subst y
  rcases x with ⟨m,c,j⟩
  change m = _ at h₁
  change c = _ at h₂
  subst m c
  refine ⟨j,rfl,?_⟩
  have hm := congrArg (fun f => (f.app V).toFunctor.obj z) hi
  change (𝟙 _ ≫ j.hom ≫ 𝟙 _) = _ at h
  rw [Category.id_comp, Category.comp_id] at h
  change _ = ((_ ≫ cellAt (eqToHom hi) V z) ≫ _) ≫ _
  erw [show cellAt (eqToHom hi) V z = eqToHom hm from eqToHom_strongTrans_app hi V z,
    Category.assoc,Category.assoc]
  exact h
end HodgeAtoms
