module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_first_iso
import Mathlib.Tactic.CategoryTheory.Slice
public section
namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicTopology

/-- The extension comparison for a composite is the composite of the comparisons. -/
theorem bigJFixed_extend_comp
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    {F : C ⥤ D} {G : D ⥤ E} [F.Additive] [G.Additive] [(F ⋙ G).Additive]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J} (K : HomologicalComplex C c)
    (e : c.Embedding c') :
    (G.mapHomologicalComplex c').map (HomologicalComplex.mapExtendCanonicalIso F K e).hom ≫
        (HomologicalComplex.mapExtendCanonicalIso G ((F.mapHomologicalComplex c).obj K) e).hom =
      (HomologicalComplex.mapExtendCanonicalIso (F ⋙ G) K e).hom := by
  ext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, rfl⟩ := hj
    simp only [HomologicalComplex.comp_f, CategoryTheory.Functor.mapHomologicalComplex_map_f]
    rw [HomologicalComplex.mapExtendCanonicalIso_hom_f F K e rfl,
      HomologicalComplex.mapExtendCanonicalIso_hom_f G ((F.mapHomologicalComplex c).obj K) e rfl,
      HomologicalComplex.mapExtendCanonicalIso_hom_f (F ⋙ G) K e rfl]
    simp only [Functor.comp_map, Functor.comp_obj]
    rw [Functor.map_comp G (F.map (K.extendXIso e rfl).hom)
        (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).inv,
      Category.assoc (G.map (F.map (K.extendXIso e rfl).hom))
        (G.map (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).inv)
        (G.map (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom ≫
          (((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K)).extendXIso e rfl).inv),
      ← Category.assoc (G.map (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).inv)
        (G.map (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom)
        (((G.mapHomologicalComplex c).obj ((F.mapHomologicalComplex c).obj K)).extendXIso e rfl).inv,
      ← Functor.map_comp G (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).inv
        (((F.mapHomologicalComplex c).obj K).extendXIso e rfl).hom,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact rfl
  · have hr : e.r j = none := e.r_eq_none j (fun i hi => hj ⟨i, hi⟩)
    have hz1 : Limits.IsZero ((K.extend e).X j) := by
      simp [HomologicalComplex.extend, hr, HomologicalComplex.extend.X, Limits.isZero_zero]
    have hz := CategoryTheory.Functor.map_isZero (F ⋙ G) hz1
    exact Limits.IsZero.eq_of_src hz _ _

local notation "Alt" => alternatingFaceMapComplex
local notation "Cmp" => alternatingFaceMapComplexCompMapHomologicalComplexIso
local notation "Ext" => ComplexShape.embeddingDownNat

set_option backward.isDefEq.respectTransparency false in
/-- A composite of simplicial comparisons gives the corresponding composite
after alternating faces and extension into nonpositive degrees. -/
theorem bigJFixed_tower_realize_comp
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Abelian C] [Abelian D] [Abelian E]
    {F : C ⥤ D} {G : D ⥤ E} {H : C ⥤ E}
    [F.Additive] [G.Additive] [H.Additive] [(F ⋙ G).Additive]
    {H₀ : C ⥤ E} [H₀.Additive] (α₁ : H ≅ H₀) (α₂ : H₀ ≅ F ⋙ G)
    {S : SimplicialObject C} {T : SimplicialObject D} {U : SimplicialObject E}
    (l : S ⋙ F ⟶ T) (k : T ⋙ G ⟶ U) (q : S ⋙ H ⟶ U)
    (hq : q = Functor.whiskerLeft S (α₁.hom ≫ α₂.hom) ≫ Functor.whiskerRight l G ≫ k) :
    let X := (Alt _).obj S
    let Y := (Alt _).obj T
    let a := (Cmp F).hom.app S ≫ (Alt _).map l
    let b := (Cmp G).hom.app T ≫ (Alt _).map k
    let c := (Cmp H).hom.app S ≫ (Alt _).map q
    (HomologicalComplex.mapExtendCanonicalIso H X Ext).hom ≫ ((Ext).extendFunctor _).map c =
      (NatIso.mapHomologicalComplex α₁ (ComplexShape.up ℤ)).hom.app (X.extend Ext) ≫
      (Functor.mapHomologicalComplexCompIso α₂.symm (ComplexShape.up ℤ)).inv.app (X.extend Ext) ≫
      (G.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.mapExtendCanonicalIso F X Ext).hom ≫ ((Ext).extendFunctor _).map a) ≫
      ((HomologicalComplex.mapExtendCanonicalIso G Y Ext).hom ≫ ((Ext).extendFunctor _).map b) := by
  intro X Y a b c
  let α := α₁.trans α₂
  have he : (NatIso.mapHomologicalComplex α (ComplexShape.up ℤ)).hom.app (X.extend Ext) =
      (NatIso.mapHomologicalComplex α₁ (ComplexShape.up ℤ)).hom.app (X.extend Ext) ≫
      (Functor.mapHomologicalComplexCompIso α₂.symm (ComplexShape.up ℤ)).inv.app (X.extend Ext) := by
    ext n
    rfl
  rw [← Category.assoc, ← he]
  have hc : c = (NatIso.mapHomologicalComplex α (ComplexShape.down ℕ)).hom.app X ≫
      (G.mapHomologicalComplex (ComplexShape.down ℕ)).map a ≫ b := by
    ext n
    simp [c,a,b,X,hq,α,alternatingFaceMapComplexCompMapHomologicalComplexIso]
  rw [hc]
  simp only [Functor.map_comp]
  have hnat := HomologicalComplex.mapExtendCanonicalIso_natTrans H X Ext α.hom
  slice_lhs 1 2 => erw [← hnat]
  erw [← bigJFixed_extend_comp X Ext]
  have hnat' := HomologicalComplex.mapExtendCanonicalIso_naturality G
    ((F.mapHomologicalComplex _).obj X) Ext a
  slice_lhs 3 4 => erw [← hnat']
  simp only [ComplexShape.Embedding.extendFunctor_map, Category.assoc,
    NatIso.mapHomologicalComplex]
  rfl

end HodgeAtoms.Stack
