module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.site_cells
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.adjoint_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

/-! # Pasting squares and retractions of étale ringed topoi of semisimplicial spaces -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite (pullbackFunctor pullbackObj pullbackFunctorCompIso topology)

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Five commuting faces of a diagram give one relation between its two outer paths. -/
theorem comp_chain_of_squares {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ : C}
    {A : X₀ ⟶ X₁} {B : X₁ ⟶ X₂} {K : X₂ ⟶ X₃} {s : X₃ ⟶ X₄} {s' : X₂ ⟶ X₅} {n : X₅ ⟶ X₆}
    {l : X₆ ⟶ X₄} {d : X₁ ⟶ X₇} {b : X₇ ⟶ X₆} {d' : X₀ ⟶ X₈} {a : X₈ ⟶ X₇} {m : X₈ ⟶ X₃}
    (hK : K ≫ s = s' ≫ n ≫ l) (hB : B ≫ s' ≫ n = d ≫ b) (hA : A ≫ d = d' ≫ a)
    (ha : a ≫ b ≫ l = m ≫ s) : (A ≫ B ≫ K) ≫ s = (d' ≫ m) ≫ s := by
  simp only [Category.assoc, hK]
  rw [reassoc_of% hB, reassoc_of% hA, ha]

/-- Six commuting faces of a diagram give one relation between its two outer paths. -/
theorem comp_chain_of_squares' {C : Type*} [Category C] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ X₈ X₉ Z : C}
    {A : X₀ ⟶ X₁} {B : X₁ ⟶ X₂} {K : X₂ ⟶ X₃} {s : X₉ ⟶ X₄} {s' : X₂ ⟶ X₅} {n : X₅ ⟶ X₆}
    {l : X₆ ⟶ X₄} {d : X₁ ⟶ X₇} {b : X₇ ⟶ X₆} {d' : X₀ ⟶ X₈} {a : X₈ ⟶ X₇} {m : X₈ ⟶ X₉}
    {s₁ : X₃ ⟶ Z} {k : Z ⟶ X₉} {f : X₅ ⟶ Z}
    (hK : K ≫ s₁ = s' ≫ f) (hf : f ≫ k ≫ s = n ≫ l) (hB : B ≫ s' ≫ n = d ≫ b)
    (hA : A ≫ d = d' ≫ a) (ha : a ≫ b ≫ l = m ≫ s) :
    (A ≫ B ≫ K ≫ s₁ ≫ k) ≫ s = (d' ≫ m) ≫ s := by
  simp only [Category.assoc]
  rw [reassoc_of% hK, hf, reassoc_of% hB, reassoc_of% hA, ha]

/-- A presheaf sends a composite of three maps to the composite in the opposite order. -/
theorem map_op_comp_three {C : Type*} [Category C] {T : Type*} [Category T] (F : Cᵒᵖ ⥤ T)
    {X₀ X₁ X₂ X₃ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) :
    F.map (a ≫ b ≫ c).op = F.map c.op ≫ F.map b.op ≫ F.map a.op := by simp

/-- A presheaf sends a composite of four maps to the composite in the opposite order. -/
theorem map_op_comp_four {C : Type*} [Category C] {T : Type*} [Category T] (F : Cᵒᵖ ⥤ T)
    {X₀ X₁ X₂ X₃ X₄ : C} (a : X₀ ⟶ X₁) (b : X₁ ⟶ X₂) (c : X₂ ⟶ X₃) (d : X₃ ⟶ X₄) :
    F.map (a ≫ b ≫ c ≫ d).op = F.map d.op ≫ F.map c.op ≫ F.map b.op ≫ F.map a.op := by simp

variable {Y E Y' E' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (b : Y ⟶ E) (m : Y' ⟶ Y) (d : Y ⟶ Y')
  (n : E' ⟶ E) (b' : Y' ⟶ E') (v : E ⟶ E')

/-- The projections from iterated base changes along the two sides of a square and a retraction,
pasted, are the projection for a second retraction. -/
theorem pullbackObj_retraction_cell (V : SimplicialSpaceEtaleSite E)
    (ψq : pullbackObj m (pullbackObj b V) ⟶ pullbackObj b' (pullbackObj n V))
    (hqr : ψq.hom.right = 𝟙 V.obj.right)
    (hql : ψq.hom.left.hom ≫ pullback.snd (b'.app V.obj.right).hom (pullbackObj n V).obj.hom.hom ≫
        pullback.snd (n.app V.obj.right).hom V.obj.hom.hom =
      pullback.snd (m.app V.obj.right).hom (pullbackObj b V).obj.hom.hom ≫
        pullback.snd (b.app V.obj.right).hom V.obj.hom.hom)
    (ψg : pullbackObj d (pullbackObj b' (pullbackObj n V)) ⟶
      pullbackObj b (pullbackObj v (pullbackObj n V)))
    (hgr : ψg.hom.right = 𝟙 V.obj.right)
    (hgl : ψg.hom.left.hom ≫ pullback.snd (b.app V.obj.right).hom
          (pullbackObj v (pullbackObj n V)).obj.hom.hom ≫
        pullback.snd (v.app V.obj.right).hom (pullbackObj n V).obj.hom.hom =
      pullback.snd (d.app V.obj.right).hom (pullbackObj b' (pullbackObj n V)).obj.hom.hom ≫
        pullback.snd (b'.app V.obj.right).hom (pullbackObj n V).obj.hom.hom)
    (c : pullbackObj v (pullbackObj n V) ⟶ V) (hcr : c.hom.right = 𝟙 V.obj.right)
    (hcl : c.hom.left.hom = pullback.snd (v.app V.obj.right).hom (pullbackObj n V).obj.hom.hom ≫
      pullback.snd (n.app V.obj.right).hom V.obj.hom.hom)
    (c' : pullbackObj d (pullbackObj m (pullbackObj b V)) ⟶ pullbackObj b V)
    (hcr' : c'.hom.right = 𝟙 V.obj.right)
    (hcl' : c'.hom.left.hom =
      pullback.snd (d.app V.obj.right).hom (pullbackObj m (pullbackObj b V)).obj.hom.hom ≫
        pullback.snd (m.app V.obj.right).hom (pullbackObj b V).obj.hom.hom) :
    (pullbackFunctor d).map ψq ≫ ψg ≫ (pullbackFunctor b).map c = c' := by
  apply pullbackObj_hom_ext_snd
  · refine Eq.trans ?_ hcr'.symm
    change ψq.hom.right ≫ ψg.hom.right ≫ c.hom.right = _
    rw [hqr, hgr, hcr]
    exact (Category.id_comp _).trans (Category.id_comp _)
  · refine Eq.trans ?_ (congrArg (· ≫ pullback.snd (b.app V.obj.right).hom V.obj.hom.hom)
      hcl'.symm)
    have h₁ : ((pullbackFunctor b).map c).hom.left.hom ≫
        pullback.snd (b.app V.obj.right).hom V.obj.hom.hom =
        pullback.snd (b.app V.obj.right).hom (pullbackObj v (pullbackObj n V)).obj.hom.hom ≫
          pullback.snd (v.app V.obj.right).hom (pullbackObj n V).obj.hom.hom ≫
          pullback.snd (n.app V.obj.right).hom V.obj.hom.hom :=
      (pullback.lift_snd _ _ _).trans (congrArg (_ ≫ ·) hcl)
    have h₂ : ((pullbackFunctor d).map ψq).hom.left.hom ≫ pullback.snd (d.app V.obj.right).hom
          (pullbackObj b' (pullbackObj n V)).obj.hom.hom =
        pullback.snd (d.app V.obj.right).hom (pullbackObj m (pullbackObj b V)).obj.hom.hom ≫
          ψq.hom.left.hom := pullback.lift_snd _ _ _
    exact comp_chain_of_squares h₁ hgl h₂ hql

/-- For an isomorphism of geometric morphisms, the conjugate of the map of inverse images is the
inverse map of direct images. -/
theorem geometricIso_conjugate_alpha_hom {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {f g : GeometricMorphism J K}
    (t : GeometricMorphism.Iso f g) :
    conjugateEquiv g.adj f.adj t.alpha.hom = t.beta.inv := by
  rw [CategoryTheory.Sheaf.geometricIso_beta_eq_conjugate t]; rfl

/-- Pasting of two squares of étale ringed topoi and a retraction gives a retraction, on inverse
images. -/
theorem ringed_retraction_cell
    (q : RingedToposMorphism.Iso ((Ringed b).comp (Ringed m)) ((Ringed n).comp (Ringed b')))
    (hq : IsBaseChangeSquare b m n b' q)
    (g : RingedToposMorphism.Iso ((Ringed b').comp (Ringed d)) ((Ringed v).comp (Ringed b)))
    (hg : IsBaseChangeSquare b' d v b g)
    (e : RingedToposMorphism.Iso ((Ringed n).comp (Ringed v))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf E)))
    (he : IsBaseChangeRetraction n v e)
    (e' : RingedToposMorphism.Iso ((Ringed m).comp (Ringed d))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)))
    (he' : IsBaseChangeRetraction m d e')
    (X : Sheaf (topology E) (Type (u + 1))) :
    (Ringed d).geometric.L.map (q.toGeometricIso.alpha.hom.app X) ≫
        g.toGeometricIso.alpha.hom.app ((Ringed n).geometric.L.obj X) ≫
          (Ringed b).geometric.L.map (e.toGeometricIso.alpha.hom.app X) =
      e'.toGeometricIso.alpha.hom.app ((Ringed b).geometric.L.obj X) := by
  have hq' := geometricIso_conjugate_alpha_hom q.toGeometricIso
  have hg' := geometricIso_conjugate_alpha_hom g.toGeometricIso
  have hE' := geometricIso_conjugate_alpha_hom e.toGeometricIso
  have hY' := geometricIso_conjugate_alpha_hom e'.toGeometricIso
  refine retraction_cell_of_direct (Ringed b).geometric.adj (Ringed m).geometric.adj
    (Ringed d).geometric.adj (Ringed n).geometric.adj (Ringed b').geometric.adj
    (Ringed v).geometric.adj q.toGeometricIso.alpha.hom g.toGeometricIso.alpha.hom
    e.toGeometricIso.alpha.hom e'.toGeometricIso.alpha.hom (fun F => ?_) X
  have goal' : e.toGeometricIso.beta.inv.app ((Ringed b).geometric.R.obj F) ≫
      (Ringed n).geometric.R.map (g.toGeometricIso.beta.inv.app F) ≫
        q.toGeometricIso.beta.inv.app ((Ringed d).geometric.R.obj F) =
      (Ringed b).geometric.R.map (e'.toGeometricIso.beta.inv.app F) := by
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun V => ?_)
    obtain ⟨ψq, hqr, hql, hqG⟩ := hq.exists_restriction V.unop
    obtain ⟨ψg, hgr, hgl, hgG⟩ := hg.exists_restriction (pullbackObj n V.unop)
    obtain ⟨c, hcr, hcl, h₁⟩ := he.exists_restriction V.unop
    obtain ⟨c', hcr', hcl', h₂⟩ := he'.exists_restriction (pullbackObj b V.unop)
    have key := pullbackObj_retraction_cell b m d n b' v V.unop ψq hqr hql ψg hgr hgl
      c hcr hcl c' hcr' hcl'
    have hF := map_op_comp_three F.obj ((pullbackFunctor d).map ψq) ψg ((pullbackFunctor b).map c)
    have h₃ := congrArg₂ (fun x y => x ≫ y) (h₁ ((Ringed b).geometric.R.obj F))
      (congrArg₂ (fun x y => x ≫ y) (hgG F) (hqG ((Ringed d).geometric.R.obj F)))
    exact h₃.trans ((hF.symm.trans (congrArg (fun z => F.obj.map z.op) key)).trans (h₂ F).symm)
  rw [← hq', ← hg', ← hE', ← hY'] at goal'
  exact goal'

variable (k : E ⟶ Y)

/-- The projections from iterated base changes along three squares and a retraction,
pasted, are the projection for a second retraction. -/
theorem pullbackObj_retraction_cell' (V : SimplicialSpaceEtaleSite E)
    (ψq : pullbackObj m (pullbackObj b V) ⟶ pullbackObj b' (pullbackObj n V))
    (hqr : ψq.hom.right = 𝟙 V.obj.right)
    (hql : ψq.hom.left.hom ≫ pullback.snd (b'.app V.obj.right).hom (pullbackObj n V).obj.hom.hom ≫
        pullback.snd (n.app V.obj.right).hom V.obj.hom.hom =
      pullback.snd (m.app V.obj.right).hom (pullbackObj b V).obj.hom.hom ≫
        pullback.snd (b.app V.obj.right).hom V.obj.hom.hom)
    (ψg : pullbackObj d (pullbackObj b' (pullbackObj n V)) ⟶
      pullbackObj b (pullbackObj v (pullbackObj n V)))
    (hgr : ψg.hom.right = 𝟙 V.obj.right)
    (hgl : ψg.hom.left.hom ≫ pullback.snd (b.app V.obj.right).hom
          (pullbackObj v (pullbackObj n V)).obj.hom.hom ≫
        pullback.snd (v.app V.obj.right).hom (pullbackObj n V).obj.hom.hom =
      pullback.snd (d.app V.obj.right).hom (pullbackObj b' (pullbackObj n V)).obj.hom.hom ≫
        pullback.snd (b'.app V.obj.right).hom (pullbackObj n V).obj.hom.hom)
    (ψf : pullbackObj v (pullbackObj n V) ⟶ pullbackObj k (pullbackObj b V))
    (hfr : ψf.hom.right = 𝟙 V.obj.right)
    (hfl : ψf.hom.left.hom ≫ pullback.snd (k.app V.obj.right).hom (pullbackObj b V).obj.hom.hom ≫
        pullback.snd (b.app V.obj.right).hom V.obj.hom.hom =
      pullback.snd (v.app V.obj.right).hom (pullbackObj n V).obj.hom.hom ≫
        pullback.snd (n.app V.obj.right).hom V.obj.hom.hom)
    (c : pullbackObj b (pullbackObj k (pullbackObj b V)) ⟶ pullbackObj b V)
    (hcr : c.hom.right = 𝟙 V.obj.right)
    (hcl : c.hom.left.hom =
      pullback.snd (b.app V.obj.right).hom (pullbackObj k (pullbackObj b V)).obj.hom.hom ≫
        pullback.snd (k.app V.obj.right).hom (pullbackObj b V).obj.hom.hom)
    (c' : pullbackObj d (pullbackObj m (pullbackObj b V)) ⟶ pullbackObj b V)
    (hcr' : c'.hom.right = 𝟙 V.obj.right)
    (hcl' : c'.hom.left.hom =
      pullback.snd (d.app V.obj.right).hom (pullbackObj m (pullbackObj b V)).obj.hom.hom ≫
        pullback.snd (m.app V.obj.right).hom (pullbackObj b V).obj.hom.hom) :
    (pullbackFunctor d).map ψq ≫ ψg ≫ (pullbackFunctor b).map ψf ≫ c = c' := by
  apply pullbackObj_hom_ext_snd
  · refine Eq.trans ?_ hcr'.symm
    change ψq.hom.right ≫ ψg.hom.right ≫ ψf.hom.right ≫ c.hom.right = _
    rw [hqr, hgr, hfr, hcr]
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.id_comp _))
  · refine Eq.trans ?_ (congrArg (· ≫ pullback.snd (b.app V.obj.right).hom V.obj.hom.hom)
      hcl'.symm)
    have h₁ : ((pullbackFunctor b).map ψf).hom.left.hom ≫ pullback.snd (b.app V.obj.right).hom
          (pullbackObj k (pullbackObj b V)).obj.hom.hom =
        pullback.snd (b.app V.obj.right).hom (pullbackObj v (pullbackObj n V)).obj.hom.hom ≫
          ψf.hom.left.hom := pullback.lift_snd _ _ _
    have h₂ : ((pullbackFunctor d).map ψq).hom.left.hom ≫ pullback.snd (d.app V.obj.right).hom
          (pullbackObj b' (pullbackObj n V)).obj.hom.hom =
        pullback.snd (d.app V.obj.right).hom (pullbackObj m (pullbackObj b V)).obj.hom.hom ≫
          ψq.hom.left.hom := pullback.lift_snd _ _ _
    change (_ ≫ _ ≫ _ ≫ c.hom.left.hom) ≫ _ = _
    rw [hcl]
    exact comp_chain_of_squares' h₁ hfl hgl h₂ hql

/-- Pasting of three squares of étale ringed topoi and a retraction gives a retraction, on inverse
images. -/
theorem ringed_retraction_cell'
    (q : RingedToposMorphism.Iso ((Ringed b).comp (Ringed m)) ((Ringed n).comp (Ringed b')))
    (hq : IsBaseChangeSquare b m n b' q)
    (g : RingedToposMorphism.Iso ((Ringed b').comp (Ringed d)) ((Ringed v).comp (Ringed b)))
    (hg : IsBaseChangeSquare b' d v b g)
    (f : RingedToposMorphism.Iso ((Ringed n).comp (Ringed v)) ((Ringed b).comp (Ringed k)))
    (hf : IsBaseChangeSquare n v b k f)
    (e : RingedToposMorphism.Iso ((Ringed k).comp (Ringed b))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)))
    (he : IsBaseChangeRetraction k b e)
    (e' : RingedToposMorphism.Iso ((Ringed m).comp (Ringed d))
      (RingedToposMorphism.id (SimplicialSpaceEtaleSite.structureSheaf Y)))
    (he' : IsBaseChangeRetraction m d e')
    (X : Sheaf (topology E) (Type (u + 1))) :
    (Ringed d).geometric.L.map (q.toGeometricIso.alpha.hom.app X) ≫
        g.toGeometricIso.alpha.hom.app ((Ringed n).geometric.L.obj X) ≫
          (Ringed b).geometric.L.map (f.toGeometricIso.alpha.hom.app X) ≫
            e.toGeometricIso.alpha.hom.app ((Ringed b).geometric.L.obj X) =
      e'.toGeometricIso.alpha.hom.app ((Ringed b).geometric.L.obj X) := by
  have hq' := geometricIso_conjugate_alpha_hom q.toGeometricIso
  have hg' := geometricIso_conjugate_alpha_hom g.toGeometricIso
  have hf' := geometricIso_conjugate_alpha_hom f.toGeometricIso
  have hE' := geometricIso_conjugate_alpha_hom e.toGeometricIso
  have hY' := geometricIso_conjugate_alpha_hom e'.toGeometricIso
  refine retraction_cell_of_direct' (Ringed b).geometric.adj (Ringed m).geometric.adj
    (Ringed d).geometric.adj (Ringed n).geometric.adj (Ringed b').geometric.adj
    (Ringed v).geometric.adj (Ringed k).geometric.adj q.toGeometricIso.alpha.hom
    g.toGeometricIso.alpha.hom f.toGeometricIso.alpha.hom
    e.toGeometricIso.alpha.hom e'.toGeometricIso.alpha.hom (fun F => ?_) X
  have goal' : (Ringed b).geometric.R.map (e.toGeometricIso.beta.inv.app F) ≫
      f.toGeometricIso.beta.inv.app ((Ringed b).geometric.R.obj F) ≫
      (Ringed n).geometric.R.map (g.toGeometricIso.beta.inv.app F) ≫
        q.toGeometricIso.beta.inv.app ((Ringed d).geometric.R.obj F) =
      (Ringed b).geometric.R.map (e'.toGeometricIso.beta.inv.app F) := by
    apply ObjectProperty.hom_ext
    refine NatTrans.ext (funext fun V => ?_)
    obtain ⟨ψq, hqr, hql, hqG⟩ := hq.exists_restriction V.unop
    obtain ⟨ψg, hgr, hgl, hgG⟩ := hg.exists_restriction (pullbackObj n V.unop)
    obtain ⟨ψf, hfr, hfl, hfG⟩ := hf.exists_restriction V.unop
    obtain ⟨c, hcr, hcl, h₁⟩ := he.exists_restriction (pullbackObj b V.unop)
    obtain ⟨c', hcr', hcl', h₂⟩ := he'.exists_restriction (pullbackObj b V.unop)
    have key := pullbackObj_retraction_cell' b m d n b' v k V.unop ψq hqr hql ψg hgr hgl
      ψf hfr hfl c hcr hcl c' hcr' hcl'
    have hF := map_op_comp_four F.obj ((pullbackFunctor d).map ψq) ψg ((pullbackFunctor b).map ψf) c
    have h₃ := congrArg₂ (fun x y => x ≫ y) (h₁ F) (congrArg₂ (fun x y => x ≫ y)
      (hfG ((Ringed b).geometric.R.obj F))
      (congrArg₂ (fun x y => x ≫ y) (hgG F) (hqG ((Ringed d).geometric.R.obj F))))
    exact h₃.trans ((hF.symm.trans (congrArg (fun z => F.obj.map z.op) key)).trans (h₂ F).symm)
  rw [← hq', ← hg', ← hf', ← hE', ← hY'] at goal'
  exact goal'

end HodgeAtoms.Stack
