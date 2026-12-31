module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.fibre_comp.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_points.fibre_map.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientSetup

attribute [local instance] CategoryTheory.uliftCategory Q_locallySmall

variable {X : Scheme.{0}}

private lemma restriction_path {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (L : A ⥤ B) (F : C ⥤ B) {a₀ a₁ a₂ a₃ : A} {b₀ b₁ : B} {c₀ c₁ c₂ c₃ : C}
    (s : a₀ = a₁) (t : a₂ = a₃) (s' : b₀ = F.obj c₀) (t' : F.obj c₃ = b₁)
    (p : L.obj a₁ = F.obj c₁) (q : L.obj a₂ = F.obj c₂)
    (α : b₀ ⟶ L.obj a₀) (β : a₁ ⟶ a₂) (γ : L.obj a₃ ⟶ b₁)
    (i : c₀ ⟶ c₁) (j : c₁ ⟶ c₂) (k : c₂ ⟶ c₃)
    (hα : eqToHom s'.symm ≫ α = F.map i ≫ eqToHom (p.symm.trans (congrArg L.obj s.symm)))
    (hβ : L.map β = eqToHom p ≫ F.map j ≫ eqToHom q.symm)
    (hγ : eqToHom (q.symm.trans (congrArg L.obj t)) ≫ γ = F.map k ≫ eqToHom t') :
    α ≫ L.map (eqToHom s ≫ β ≫ eqToHom t) ≫ γ =
      eqToHom s' ≫ F.map (i ≫ j ≫ k) ≫ eqToHom t' := by
  subst a₀ a₃ b₀ b₁
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hα hγ ⊢
  rw [hα, hβ]
  simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, hγ]

/-- Comparison along a slice map of the structural arrow into the pullback
of a point, including the atlas and iterated pullback identifications. -/
lemma atlas_restriction_path (S : ConeQuotientSetup X)
    {T₀ T₁ T₂ : Over X} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁) (x : S.Q.obj ⟨op T₀⟩)
    (d : T₁ ⟶ S.H) (v : S.trivialQuotObj T₁ d ⟶ (S.Q.map f.op.toLoc).toFunctor.obj x)
    (s' : (S.atlasTrans.app ⟨op T₂.left⟩).toFunctor.obj
        (((schemeStack S.H.left).toSchPseudofunctor.map g.left.op.toLoc).toFunctor.obj ⟨⟨d.left⟩⟩) =
      (S.fibFunctor T₂).obj (S.trivialQuotObj T₂ (g ≫ d)))
    (t : (S.fibFunctor T₁).obj ((S.Q.map f.op.toLoc).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map f.left.op.toLoc).toFunctor.obj ((S.fibFunctor T₀).obj x))
    (t' : (S.fibFunctor T₂).obj ((S.Q.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj x) =
      (S.Z.X.toSchPseudofunctor.map (f.left.op.toLoc ≫ g.left.op.toLoc)).toFunctor.obj
        ((S.fibFunctor T₀).obj x)) :
    (S.atlasTrans.naturality g.left.op.toLoc).hom.toNatTrans.app ⟨⟨d.left⟩⟩ ≫
      (S.Z.X.toSchPseudofunctor.map g.left.op.toLoc).toFunctor.map
        (eqToHom (S.atlasTrans_objOver T₁ d) ≫ (S.fibFunctor T₁).map v ≫ eqToHom t) ≫
      (S.Z.X.toSchPseudofunctor.mapComp f.left.op.toLoc g.left.op.toLoc).inv.toNatTrans.app
        ((S.fibFunctor T₀).obj x) =
    eqToHom s' ≫
      (S.fibFunctor T₂).map ((S.trivialQuotObjPullIso g d).inv ≫
        (S.Q.map g.op.toLoc).toFunctor.map v ≫
        (S.Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app x) ≫ eqToHom t' := by
  obtain ⟨p, q, hv⟩ := S.pull_map_fibFunctor_over g v
  let L := (S.Z.X.toSchPseudofunctor.map g.left.op.toLoc).toFunctor
  let s := S.atlasTrans_objOver T₁ d
  have hα := S.atlasTrans_naturalityOver g d d.left rfl s'.symm (p.symm.trans (congrArg L.obj s.symm))
  have hγ := S.mapComp_inv_fibFunctor_over f g x t' (q.symm.trans (congrArg L.obj t))
  have h := restriction_path L (S.fibFunctor T₂) s t s' t' p q
    ((S.atlasTrans.naturality g.left.op.toLoc).hom.toNatTrans.app ⟨⟨d.left⟩⟩)
    ((S.fibFunctor T₁).map v)
    ((S.Z.X.toSchPseudofunctor.mapComp f.left.op.toLoc g.left.op.toLoc).inv.toNatTrans.app
      ((S.fibFunctor T₀).obj x))
    (S.trivialQuotObjPullIso g d).inv ((S.Q.map g.op.toLoc).toFunctor.map v)
    ((S.Q.mapComp f.op.toLoc g.op.toLoc).inv.toNatTrans.app x)
    hα hv hγ
  with_reducible_and_instances exact h

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientSetup
