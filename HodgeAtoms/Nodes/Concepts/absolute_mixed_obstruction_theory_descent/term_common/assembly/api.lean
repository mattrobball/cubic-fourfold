module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover_models
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Lf" => dmStackDerivedPullback
local notation "Desc" => RelativeDmCotangentDescent

/-- Pull an arrow on one principal cover to a common cover. After the
cotangent comparison of the common cover it is the source comparison followed
by the cotangent comparison of the original stack. -/
theorem stageArrow_onCommonCover
    {Z₁ B P U X S Z D W T : StackInGroupoids.{0}}
    (hZ₁ : IsDeligneMumford Z₁) (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W) (hB : IsAlgebraicStack B)
    (hU : IsAlgebraicStack U) (hS : IsAlgebraicStack S) (hD : IsAlgebraicStack D)
    (hT : IsAlgebraicStack T)
    {f : St Z₁ ⟶ St B} {r : St P ⟶ St U} {m : St X ⟶ St S} {t : St Z ⟶ St D} {h : St W ⟶ St T}
    {cov : St P ⟶ St Z₁} {b : St U ⟶ St B} {p : St P ⟶ St X} {s : St U ⟶ St S}
    {g : St Z ⟶ St Z₁} {i : St D ⟶ St B} {π : St W ⟶ St Z} {b' : St T ⟶ St D}
    {u : St W ⟶ St P} {ρ : St T ⟶ St U}
    (cell : cov ≫ f ≅ r ≫ b) (e : p ≫ m ≅ r ≫ s) (d : g ≫ f ≅ t ≫ i)
    (cell' : π ≫ t ≅ h ≫ b') (c : u ≫ r ≅ h ≫ ρ) (σ : π ≫ g ≅ u ≫ cov)
    (β : b' ≫ i ≅ ρ ≫ b)
    (thin : ∀ {x y : St W ⟶ St B} (c c' : x ≅ y), c = c')
    (A : RelativeDmCotangentPresentation f) (C : RelativeDmCotangentPresentation r)
    (L : RelativeDmCotangentPresentation m) (E : RelativeDmCotangentPresentation t)
    (K : RelativeDmCotangentPresentation h)
    {R : DerivedCategory (DifferentialStackModules Z₁)}
    (w : (Lf cov hZ₁ hP).obj R ⟶ (Lf cov hZ₁ hP).obj (A.cotangentObject hZ₁ hB))
    (j : (Lf cov hZ₁ hP).obj R ⟶ (Lf p hX hP).obj (L.cotangentObject hX hS))
    (hw : w ≫ (Desc hZ₁ hP hB hU f r cov b cell A C).val =
      j ≫ (Desc hX hP hS hU m r p s e L C).val) :
    coveredArrowOnSquare (dmDerivedPullbackSquareOfTwoCell g π cov u σ hZ₁ hZ hP hW) w ≫
        (Lf π hZ hW).map (Desc hZ₁ hZ hB hD f t g i d A E).val ≫
        (Desc hZ hW hD hT t h π b' cell' E K).val =
      (dmDerivedPullbackSquareOfTwoCell g π cov u σ hZ₁ hZ hP hW).hom.app R ≫
        (Lf u hP hW).map j ≫
        (dmDerivedPullbackCompIso p u hX hP hW).inv.app (L.cotangentObject hX hS) ≫
        (Desc hX hW hS hT m h (u ≫ p) (ρ ≫ s)
          ((Bicategory.associator u p m) ≪≫ Bicategory.whiskerLeftIso u e ≪≫
            (Bicategory.associator u r s).symm ≪≫ Bicategory.whiskerRightIso c s ≪≫
            Bicategory.associator h ρ s) L K).val := by
  have h₁ := relativeDmCotangentDescent_comp_eq_comp hZ₁ hZ hP hW hB hD hU hT
    (e₁ := d) (e₁' := cell') (e₂ := cell) (e₂' := c) σ β (thin _ _) A E C K
  have h₂ := relativeDmCotangentDescent_comp hX hP hW hS hU hT (e := e) (e' := c) L C K
  have h₃ := congrArg (Lf u hP hW).map hw
  simp only [Functor.map_comp] at h₃
  rw [h₂]
  unfold coveredArrowOnSquare
  simp only [dmDerivedPullbackSquareOfTwoCell, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Category.assoc]
  rw [h₁]
  simp only [Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% h₃]

variable {S : Scheme.{0}} {X Y Z B C D : StackOver S}
    {p : StackOver.Hom X B} {q : StackOver.Hom Y C} {t : StackOver.Hom Z D}
    {hX : IsDeligneMumford X.X} {hY : IsDeligneMumford Y.X}
    {hB : IsAlgebraicStack B.X} {hC : IsAlgebraicStack C.X}
    {U V W : StackInGroupoids.{0}} {s : StackInGroupoids.Hom U X.X}
    {r : StackInGroupoids.Hom V Y.X}

/-- Two marked stage models give a comparison on a common cover, once their
sources are identified compatibly with one map to the original stack and the
common cover is a cotangent base change of the common stage. -/
theorem AbsoluteMixedStageModel.onCommonCover_of_marked
    (N : AbsoluteMixedStageModel p.left hX hB s)
    (M : AbsoluteMixedStageModel q.left hY hC r)
    (hZ : IsDeligneMumford Z.X) (hD : IsAlgebraicStack D.X)
    (g : StackOver.Hom Z X) (i : StackOver.Hom D B)
    (f : StackOver.Hom Z Y) (l : StackOver.Hom D C)
    (e : (g.left ≫ p.left : St Z.X ⟶ St B.X) ≅ t.left ≫ i.left)
    (d : (f.left ≫ q.left : St Z.X ⟶ St C.X) ≅ t.left ≫ l.left)
    (π : StackInGroupoids.Hom W Z.X) (hW : IsDeligneMumford W)
    {M₀ T U₁ U₂ : StackInGroupoids.{0}} {S₀ : Scheme.{0}} (hM : IsDeligneMumford M₀)
    (hS : IsAlgebraicStack (schemeStack S₀)) (hT : IsAlgebraicStack T)
    (hU₁ : IsAlgebraicStack U₁) (hU₂ : IsAlgebraicStack U₂)
    {m : St M₀ ⟶ St (schemeStack S₀)} (L : RelativeDmCotangentPresentation m)
    {E : DerivedCategory (DifferentialStackModules M₀)} (φ : E ⟶ L.cotangentObject hM hS)
    {r₁ : St U ⟶ St U₁} {b₁ : St U₁ ⟶ St B.X} {p₁ : St U ⟶ St M₀} {t₁ : St U₁ ⟶ St (schemeStack S₀)}
    (cell₁ : (s ≫ p.left : St U ⟶ St B.X) ≅ r₁ ≫ b₁) (e₁ : p₁ ≫ m ≅ r₁ ≫ t₁)
    (C₁ : RelativeDmCotangentPresentation r₁)
    {r₂ : St V ⟶ St U₂} {b₂ : St U₂ ⟶ St C.X} {p₂ : St V ⟶ St M₀} {t₂ : St U₂ ⟶ St (schemeStack S₀)}
    (cell₂ : (r ≫ q.left : St V ⟶ St C.X) ≅ r₂ ≫ b₂) (e₂ : p₂ ≫ m ≅ r₂ ≫ t₂)
    (C₂ : RelativeDmCotangentPresentation r₂)
    (j₁ : (Lf s hX N.hP).obj (DerivedCategory.Q.obj N.R) ≅ (Lf p₁ hM N.hP).obj E)
    (j₂ : (Lf r hY M.hP).obj (DerivedCategory.Q.obj M.R) ≅ (Lf p₂ hM M.hP).obj E)
    (hw₁ : N.w ≫ (Desc hX N.hP hB hU₁ p.left r₁ s b₁ cell₁ N.A C₁).val =
      j₁.hom ≫ (Lf p₁ hM N.hP).map φ ≫ (Desc hM N.hP hS hU₁ m r₁ p₁ t₁ e₁ L C₁).val)
    (hw₂ : M.w ≫ (Desc hY M.hP hC hU₂ q.left r₂ r b₂ cell₂ M.A C₂).val =
      j₂.hom ≫ (Lf p₂ hM M.hP).map φ ≫ (Desc hM M.hP hS hU₂ m r₂ p₂ t₂ e₂ L C₂).val)
    {h : St W ⟶ St T} {b' : St T ⟶ St D.X} (cell' : (π ≫ t.left : St W ⟶ St D.X) ≅ h ≫ b')
    {u : St W ⟶ St U} {v : St W ⟶ St V} {ρ₁ : St T ⟶ St U₁} {ρ₂ : St T ⟶ St U₂}
    (c₁ : u ≫ r₁ ≅ h ≫ ρ₁) (c₂ : v ≫ r₂ ≅ h ≫ ρ₂)
    (σ₁ : (π ≫ g.left : St W ⟶ St X.X) ≅ u ≫ s) (σ₂ : (π ≫ f.left : St W ⟶ St Y.X) ≅ v ≫ r)
    (β₁ : b' ≫ i.left ≅ ρ₁ ≫ b₁) (β₂ : b' ≫ l.left ≅ ρ₂ ≫ b₂) (β₀ : ρ₂ ≫ t₂ ≅ ρ₁ ≫ t₁)
    (thin₁ : ∀ {x y : St W ⟶ St B.X} (c c' : x ≅ y), c = c')
    (thin₂ : ∀ {x y : St W ⟶ St C.X} (c c' : x ≅ y), c = c')
    (κ : v ≫ p₂ ≅ u ≫ p₁)
    (P : RelativeDmCotangentPresentation t.left) (K : RelativeDmCotangentPresentation h)
    (hK : IsIso (Desc hZ hW hD hT t.left h π b' cell' P K).val)
    (j : (Lf f.left hY hZ).obj (DerivedCategory.Q.obj M.R) ≅
      (Lf g.left hX hZ).obj (DerivedCategory.Q.obj N.R))
    (hj : Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism f.left hY hZ)
      (inducedEtaleRingedToposMorphism g.left hX hZ) M.R N.R j)
    (hjj' : (Lf π hZ hW).map j.hom ≫
        (dmDerivedPullbackSquareOfTwoCell g.left π s u σ₁ hX hZ N.hP hW).hom.app _ ≫
        (Lf u N.hP hW).map j₁.hom =
      (dmDerivedPullbackSquareOfTwoCell f.left π r v σ₂ hY hZ M.hP hW).hom.app _ ≫
        (Lf v M.hP hW).map j₂.hom ≫
        (dmDerivedPullbackSquareOfTwoCell p₂ v p₁ u κ hM M.hP N.hP hW).hom.app E) :
    AbsoluteMixedStageModel.onCommonCover (p := p) (q := q) (t := t)
      N M hZ hD g i f l e d π hW := by
  refine ⟨P, j, u, v, dmDerivedPullbackSquareOfTwoCell g.left π s u σ₁ hX hZ N.hP hW,
    dmDerivedPullbackSquareOfTwoCell f.left π r v σ₂ hY hZ M.hP hW, hj, ?_⟩
  have hjj := congrArg (· ≫ (dmDerivedPullbackCompIso p₁ u hM N.hP hW).inv.app E) hjj'
  have hκ : (dmDerivedPullbackSquareOfTwoCell p₂ v p₁ u κ hM M.hP N.hP hW).hom.app E ≫
      (dmDerivedPullbackCompIso p₁ u hM N.hP hW).inv.app E =
      (dmDerivedPullbackCompIso p₂ v hM M.hP hW).inv.app E ≫
        (dmEtaleDerivedTwoMorphism hM hW κ).hom.app E := by
    simp only [dmDerivedPullbackSquareOfTwoCell, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
      Category.assoc, Iso.hom_inv_id_app]
    exact congrArg _ (Category.comp_id _)
  simp only [Category.assoc] at hjj
  rw [hκ] at hjj
  have h₁ := stageArrow_onCommonCover hX N.hP hM hZ hW hB hU₁ hS hD hT cell₁ e₁ e cell' c₁ σ₁ β₁
    thin₁ N.A C₁ L P K N.w (j₁.hom ≫ (Lf p₁ hM N.hP).map φ) (by simpa only [Category.assoc] using hw₁)
  have h₂ := stageArrow_onCommonCover hY M.hP hM hZ hW hC hU₂ hS hD hT cell₂ e₂ d cell' c₂ σ₂ β₂
    thin₂ M.A C₂ L P K M.w (j₂.hom ≫ (Lf p₂ hM M.hP).map φ) (by simpa only [Category.assoc] using hw₂)
  have h₃ := cotangentDescentTwoCellTransport hM hW hS hT κ β₀
    ((Bicategory.associator v p₂ m) ≪≫ Bicategory.whiskerLeftIso v e₂ ≪≫
      (Bicategory.associator v r₂ t₂).symm ≪≫ Bicategory.whiskerRightIso c₂ t₂ ≪≫
      Bicategory.associator h ρ₂ t₂)
    ((Bicategory.associator u p₁ m) ≪≫ Bicategory.whiskerLeftIso u e₁ ≪≫
      (Bicategory.associator u r₁ t₁).symm ≪≫ Bicategory.whiskerRightIso c₁ t₁ ≪≫
      Bicategory.associator h ρ₁ t₁)
    (iso_to_schemeStack_eq _ _) L K
  have n₁ : (Lf u N.hP hW).map ((Lf p₁ hM N.hP).map φ) ≫
      (dmDerivedPullbackCompIso p₁ u hM N.hP hW).inv.app _ =
      (dmDerivedPullbackCompIso p₁ u hM N.hP hW).inv.app E ≫ (Lf (u ≫ p₁) hM hW).map φ :=
    (dmDerivedPullbackCompIso p₁ u hM N.hP hW).inv.naturality φ
  have n₂ : (Lf v M.hP hW).map ((Lf p₂ hM M.hP).map φ) ≫
      (dmDerivedPullbackCompIso p₂ v hM M.hP hW).inv.app _ =
      (dmDerivedPullbackCompIso p₂ v hM M.hP hW).inv.app E ≫ (Lf (v ≫ p₂) hM hW).map φ :=
    (dmDerivedPullbackCompIso p₂ v hM M.hP hW).inv.naturality φ
  have n₃ : (Lf (v ≫ p₂) hM hW).map φ ≫ (dmEtaleDerivedTwoMorphism hM hW κ).hom.app _ =
      (dmEtaleDerivedTwoMorphism hM hW κ).hom.app E ≫ (Lf (u ≫ p₁) hM hW).map φ :=
    (dmEtaleDerivedTwoMorphism hM hW κ).hom.naturality φ
  apply (cancel_mono (Desc hZ hW hD hT t.left h π b' cell' P K).val).mp
  simp only [Category.assoc]
  rw [h₁, h₂, h₃]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n₁, reassoc_of% n₂, reassoc_of% hjj, ← reassoc_of% n₃]
  simp only [Iso.hom_inv_id_app_assoc]

end HodgeAtoms
