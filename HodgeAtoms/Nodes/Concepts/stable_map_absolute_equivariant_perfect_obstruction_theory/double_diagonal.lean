module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.lisse_etale_relative_cotangent_public.representedSmoothCech
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.semi_simplex_double
import HodgeAtoms.Nodes.«def».stack_layer.strictify_represented_diagram_map
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition

public noncomputable section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
universe u

theorem strictifyRetraction {A B : SchemePresheaf.{u}}
    {P Q : SchPseudofunctor.{u}}
    (e : Bicategory.Equivalence P (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} A))
    (d : Bicategory.Equivalence Q (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} B))
    (a : P ⟶ Q) (b : Q ⟶ P) (r : a ≫ b ≅ 𝟙 P) :
    homOfStrongTrans (e.inv ≫ a ≫ d.hom) ≫ homOfStrongTrans (d.inv ≫ b ≫ e.hom) = 𝟙 A := by
  rw [← homOfStrongTrans_functorial.2.1, ← homOfStrongTrans_functorial.1]
  apply homOfStrongTrans_functorial.2.2
  exact Bicategory.associator _ _ _ ≪≫ whiskerLeftIso e.inv
    (Bicategory.associator a _ _ ≪≫ whiskerLeftIso a
      ((Bicategory.associator d.hom d.inv _).symm ≪≫
        whiskerRightIso d.unit.symm _ ≪≫ Bicategory.leftUnitor _) ≪≫
      (Bicategory.associator _ _ _).symm ≪≫ whiskerRightIso r _ ≪≫ Bicategory.leftUnitor _) ≪≫
    e.counit

theorem strictifyDoubleSection
    (F : LocallyDiscrete SemiSimplexCategoryᵒᵖ ⥤ᵖ SchPseudofunctor.{u})
    (A : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (E : ∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
      (F.obj ⟨n⟩) (CategoryTheory.Pseudofunctor.ofPresheaf.{u+1}
        (Spaces.AlgSpace.toPresheaf.obj (A n))))
    (c : ∀ n : SemiSimplexCategoryᵒᵖ, F.obj ⟨n⟩ ⟶ F.obj ⟨semiSimplexDoubleFunctor.op.obj n⟩)
    (sq : ∀ {i j : SemiSimplexCategoryᵒᵖ} (g : i ⟶ j),
      F.map g.toLoc ≫ c j ≅ c i ≫ F.map (semiSimplexDoubleFunctor.op.map g).toLoc)
    (h₁ : ∀ n, c n ≫ F.map (semiSimplexDoubleTheta₁.app n.unop).op.toLoc ≅ 𝟙 _)
    (h₂ : ∀ n, c n ≫ F.map (semiSimplexDoubleTheta₂.app n.unop).op.toLoc ≅ 𝟙 _) :
    let Y := strictifyRepresentedDiagram F A E
    ∃ δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y,
      δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y ∧ δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y ∧
      ∀ n, (δ.app n).hom = homOfStrongTrans ((E n).inv ≫
        c n ≫ (E (semiSimplexDoubleFunctor.op.obj n)).hom) := by
  let Y := strictifyRepresentedDiagram F A E
  let δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y := strictifyRepresentedDiagramMap
    (F := F) (G := semiSimplexDoubleFunctor.op.toPseudofunctor.comp F)
    c (fun {_ _} g => sq g) (fun n => (E n))
      (fun n => (E (semiSimplexDoubleFunctor.op.obj n)))
  refine ⟨δ, ?_, ?_, fun _ => rfl⟩
  · apply NatTrans.ext
    funext n
    rw [NatTrans.comp_app, semiSimplexDoubleMap₁_app]
    apply ObjectProperty.hom_ext
    exact strictifyRetraction (E n) (E (semiSimplexDoubleFunctor.op.obj n))
      (c n) (F.map (semiSimplexDoubleTheta₁.app n.unop).op.toLoc) (h₁ n)
  · apply NatTrans.ext
    funext n
    rw [NatTrans.comp_app, semiSimplexDoubleMap₂_app]
    apply ObjectProperty.hom_ext
    exact strictifyRetraction (E n) (E (semiSimplexDoubleFunctor.op.obj n))
      (c n) (F.map (semiSimplexDoubleTheta₂.app n.unop).op.toLoc) (h₂ n)

set_option backward.isDefEq.respectTransparency true in
theorem relativeCechDoubleDiagonalModels {U G : SchPseudofunctor.{u}}
    (f : G ⟶ G) (α : U ⟶ G)
    (A : SemiSimplexCategoryᵒᵖ → Spaces.AlgSpace.{u})
    (E : ∀ n : SemiSimplexCategoryᵒᵖ, Bicategory.Equivalence
      ((relativeCechDiagram.{u+1,u,u,u+1} (C := Scheme.{u}) f α).obj ⟨n⟩)
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u+1} (Spaces.AlgSpace.toPresheaf.obj (A n)))) :
    let Y := strictifyRepresentedDiagram (relativeCechDiagram.{u+1,u,u,u+1}
      (C := Scheme.{u}) f α) A E
    ∃ δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y,
      δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y ∧ δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y ∧
      ∀ n, (δ.app n).hom = homOfStrongTrans ((E n).inv ≫
        relativeCechReindex.{u+1,u,u,u+1} (Prod.fst ∘ (semiSimplexDoubleIdx n.unop).symm) f α ≫ (E (semiSimplexDoubleFunctor.op.obj n)).hom) := by
  let F := relativeCechDiagram.{u+1,u,u,u+1} (C := Scheme.{u}) f α
  let Y := strictifyRepresentedDiagram F A E
  let q (n : SemiSimplexCategory) := Prod.fst ∘ (semiSimplexDoubleIdx n).symm
  let c (n : SemiSimplexCategoryᵒᵖ) : F.obj ⟨n⟩ ⟶ F.obj ⟨semiSimplexDoubleFunctor.op.obj n⟩ :=
    relativeCechReindex.{u+1,u,u,u+1} (q n.unop) f α
  let sq {i j : SemiSimplexCategoryᵒᵖ} (g : i ⟶ j) :
      F.map g.toLoc ≫ c j ≅ c i ≫ F.map (semiSimplexDoubleFunctor.op.map g).toLoc := by
    have he : semiSimplexVertexMap g.unop ∘ q j.unop =
        q i.unop ∘ semiSimplexVertexMap (semiSimplexDoubleFunctor.map g.unop) :=
      congrArg (fun z => Prod.fst ∘ z) (semiSimplexDoubleIdx_symm_map g.unop)
    exact (relativeCechReindexComp.{u+1,u,u,u+1} (semiSimplexVertexMap g.unop) (q j.unop) f α).symm ≪≫
      eqToIso (congrArg (fun z => relativeCechReindex.{u+1,u,u,u+1} z f α) he) ≪≫
      relativeCechReindexComp.{u+1,u,u,u+1} (q i.unop) (semiSimplexVertexMap (semiSimplexDoubleFunctor.map g.unop)) f α
  let back (n : SemiSimplexCategoryᵒᵖ)
      (g : n.unop ⟶ semiSimplexDoubleFunctor.obj n.unop)
      (hg : q n.unop ∘ semiSimplexVertexMap g = id) :
      c n ≫ F.map g.op.toLoc ≅ 𝟙 _ :=
    (relativeCechReindexComp.{u+1,u,u,u+1} (q n.unop) (semiSimplexVertexMap g) f α).symm ≪≫
      eqToIso (congrArg (fun z => relativeCechReindex.{u+1,u,u,u+1} z f α) hg) ≪≫
      relativeCechReindexId.{u+1,u,u,u+1} (Fin (n.unop.len + 1)) f α
  exact strictifyDoubleSection F A E c (fun {_ _} g => sq g)
    (fun n => back n (semiSimplexDoubleTheta₁.app n.unop) (congrArg (fun z => Prod.fst ∘ z) (semiSimplexDoubleIdx_symm_theta₁ n.unop)))
    (fun n => back n (semiSimplexDoubleTheta₂.app n.unop) (congrArg (fun z => Prod.fst ∘ z) (semiSimplexDoubleIdx_symm_theta₂ n.unop)))

theorem relativeCechDoubleDiagonal (X : StackInGroupoids.{u}) (hX : IsAlgebraicStack X)
    (a : SmoothAtlas X.toSchPseudofunctor) :
    let Y := representedSmoothCech X hX a
    ∃ δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y,
      δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y ∧ δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y := by
  let f : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let models := relativeCechAlgebraicSpaceModels hX f (stackIdentity_isRepresentable X) a
  obtain ⟨δ, hp, hq, -⟩ := relativeCechDoubleDiagonalModels f a.map
    (fun n => (models n).1.1) (fun n => (models n).1.2)
  exact ⟨δ, hp, hq⟩

end HodgeAtoms.Stack
