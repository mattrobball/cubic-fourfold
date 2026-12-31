module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.laws.conormal_comp
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.action_squares
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorFpqcSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Left whiskering by a fixed object preserves pullback squares in a Cartesian
monoidal category. -/
theorem isPullback_whiskerLeft {C : Type*} [Category C] [CartesianMonoidalCategory C] (G : C)
    {X₁ X₂ Y₁ Y₂ : C} {f : X₁ ⟶ X₂} {g : X₁ ⟶ Y₁} {h : X₂ ⟶ Y₂} {k : Y₁ ⟶ Y₂}
    (sq : IsPullback f g h k) : IsPullback (G ◁ f) (G ◁ g) (G ◁ h) (G ◁ k) := by
  refine ⟨⟨by rw [← whiskerLeft_comp, ← whiskerLeft_comp, sq.w]⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift (s.fst ≫ fst G X₂)
      (sq.lift (s.fst ≫ snd G X₂) (s.snd ≫ snd G Y₁) (by
        have hc := congrArg (fun t => t ≫ snd G Y₂) s.condition
        simpa only [Category.assoc, whiskerLeft_snd] using hc))) ?_ ?_ ?_⟩⟩
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, sq.lift_fst]
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · have hc := congrArg (fun t => t ≫ fst G Y₂) s.condition
      simp only [Category.assoc, whiskerLeft_fst] at hc
      simpa using hc
    · simp only [Category.assoc, whiskerLeft_snd, lift_snd_assoc, sq.lift_snd]
  · intro s m hm₁ hm₂
    apply CartesianMonoidalCategory.hom_ext
    · have hc := congrArg (fun t => t ≫ fst G X₂) hm₁
      simpa only [Category.assoc, whiskerLeft_fst, lift_fst] using hc
    · have h₁ : (m ≫ snd G X₁) ≫ f = s.fst ≫ snd G X₂ := by
        have hc := congrArg (fun t => t ≫ snd G X₂) hm₁
        simpa only [Category.assoc, whiskerLeft_snd] using hc
      have h₂ : (m ≫ snd G X₁) ≫ g = s.snd ≫ snd G Y₁ := by
        have hc := congrArg (fun t => t ≫ snd G Y₁) hm₂
        simpa only [Category.assoc, whiskerLeft_snd] using hc
      simp only [lift_snd]
      exact sq.hom_ext (by rw [sq.lift_fst]; exact h₁) (by rw [sq.lift_snd]; exact h₂)

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {Z W : Over S} [ModObj G Z] [ModObj G W]

/-- The projection square of an equivariant morphism, in the slice category. -/
theorem equivariant_snd_square_over (i : Z ⟶ W) [IsModHom G i] :
    IsPullback (G ◁ i) (snd G Z) (snd G W) i := by
  refine ⟨⟨whiskerLeft_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift (s.fst ≫ fst G W) s.snd) ?_ ?_ ?_⟩⟩
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using s.condition.symm
  · intro s
    simp
  · intro s m h₁ h₂
    apply CartesianMonoidalCategory.hom_ext
    · simp [← h₁]
    · simpa using h₂

/-- The action square of an equivariant morphism, in the slice category. -/
theorem equivariant_smul_square_over (i : Z ⟶ W) [IsModHom G i] :
    IsPullback (G ◁ i) (ModObj.smul (M := G) (X := Z)) (ModObj.smul (M := G) (X := W)) i := by
  have act (Y : Over S) [ModObj G Y] (Q : Over S) (f : Q ⟶ G) (y : Q ⟶ Y) :
      f • y = lift f y ≫ ModObj.smul (M := G) (X := Y) := rfl
  let shear (Y : Over S) [ModObj G Y] : G ⊗ Y ≅ G ⊗ Y :=
    { hom := lift (fst G Y) (ModObj.smul (M := G) (X := Y))
      inv := lift (fst G Y) ((ι[G] ▷ Y) ≫ ModObj.smul (M := G) (X := Y))
      hom_inv_id := by
        let : MulAction (G ⊗ Y ⟶ G) (G ⊗ Y ⟶ Y) := Hom.mulAction (G ⊗ Y)
        let : Group (G ⊗ Y ⟶ G) := Hom.group
        have h : (fst G Y)⁻¹ • fst G Y • snd G Y = snd G Y := inv_smul_smul _ _
        simp only [act, lift_fst_snd, Category.id_comp, Hom.inv_def] at h
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simpa using h
      inv_hom_id := by
        let : MulAction (G ⊗ Y ⟶ G) (G ⊗ Y ⟶ Y) := Hom.mulAction (G ⊗ Y)
        let : Group (G ⊗ Y ⟶ G) := Hom.group
        have h : fst G Y • (fst G Y)⁻¹ • snd G Y = snd G Y := smul_inv_smul _ _
        simp only [act, Hom.inv_def] at h
        have e : lift (fst G Y ≫ ι[G]) (snd G Y) = ι[G] ▷ Y := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [e] at h
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simpa using h }
  have hsnd (Y : Over S) [ModObj G Y] : (shear Y).hom ≫ snd G Y = ModObj.smul (M := G) (X := Y) :=
    lift_snd _ _
  have hsh : IsPullback (G ◁ i) (shear Z).hom (shear W).hom (G ◁ i) := by
    have : IsIso (shear Z).hom := (shear Z).isIso_hom
    have : IsIso (shear W).hom := (shear W).isIso_hom
    refine IsPullback.of_vert_isIso ⟨?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp [shear]
    · simp only [shear, Category.assoc, lift_snd, whiskerLeft_snd]
      rw [lift_snd_assoc]
      exact ‹IsModHom G i›.smul_hom.symm
  have := hsh.paste_vert (equivariant_snd_square_over (G := G) i)
  rwa [hsnd, hsnd] at this

/-- Naturality of the associator at an equivariant morphism, as a pullback square
(the vertical maps are isomorphisms). -/
theorem associator_square_over (i : Z ⟶ W) :
    IsPullback ((G ⊗ G) ◁ i) (α_ G G Z).hom (α_ G G W).hom (G ◁ (G ◁ i)) := by
  refine IsPullback.of_vert_isIso ⟨?_⟩
  simp

/-- The unit square: pulling `G ◁ i` back along the unit section `η ▷ W` gives
the square with top `i` and side `η ▷ Z`. -/
theorem equivariant_unit_square_over (i : Z ⟶ W) :
    IsPullback i ((λ_ Z).inv ≫ η[G] ▷ Z) ((λ_ W).inv ≫ η[G] ▷ W) (G ◁ i) := by
  have huZsnd : ((λ_ Z).inv ≫ η[G] ▷ Z) ≫ snd G Z = 𝟙 Z := by
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  have huWsnd : ((λ_ W).inv ≫ η[G] ▷ W) ≫ snd G W = 𝟙 W := by
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.snd ≫ snd G Z) ?_ ?_ ?_⟩⟩
  · calc i ≫ ((λ_ W).inv ≫ η[G] ▷ W) =
        ((λ_ Z).inv ≫ (𝟙_ (Over S) ◁ i)) ≫ (η[G] ▷ W) := by
          rw [← Category.assoc, leftUnitor_inv_naturality]
      _ = (λ_ Z).inv ≫ ((𝟙_ (Over S) ◁ i) ≫ (η[G] ▷ W)) := Category.assoc _ _ _
      _ = (λ_ Z).inv ≫ ((η[G] ▷ Z) ≫ (G ◁ i)) := congrArg _ (whisker_exchange η[G] i)
      _ = ((λ_ Z).inv ≫ η[G] ▷ Z) ≫ (G ◁ i) := (Category.assoc _ _ _).symm
  · intro s
    calc (s.snd ≫ snd G Z) ≫ i = s.snd ≫ (snd G Z ≫ i) := Category.assoc _ _ _
      _ = s.snd ≫ ((G ◁ i) ≫ snd G W) := congrArg _ (whiskerLeft_snd G i).symm
      _ = (s.snd ≫ (G ◁ i)) ≫ snd G W := (Category.assoc _ _ _).symm
      _ = (s.fst ≫ ((λ_ W).inv ≫ η[G] ▷ W)) ≫ snd G W :=
        congrArg (· ≫ snd G W) s.condition.symm
      _ = s.fst := by rw [Category.assoc, huWsnd, Category.comp_id]
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · have hc : s.fst ≫ ((λ_ W).inv ≫ η[G] ▷ W) ≫ fst G W = s.snd ≫ fst G Z := by
        have hcc := congrArg (fun t => t ≫ fst G W) s.condition
        simpa only [Category.assoc, whiskerLeft_fst] using hcc
      have h1 : ((λ_ Z).inv ≫ η[G] ▷ Z) ≫ fst G Z =
          ((λ_ Z).inv ≫ fst (𝟙_ (Over S)) Z) ≫ η[G] := by
        rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
      have h2 : ((λ_ W).inv ≫ η[G] ▷ W) ≫ fst G W =
          ((λ_ W).inv ≫ fst (𝟙_ (Over S)) W) ≫ η[G] := by
        rw [Category.assoc, whiskerRight_fst, ← Category.assoc]
      have hπ : s.snd ≫ snd G Z ≫ (λ_ Z).inv ≫ fst (𝟙_ (Over S)) Z =
          s.fst ≫ (λ_ W).inv ≫ fst (𝟙_ (Over S)) W :=
        Subsingleton.elim _ _
      calc (s.snd ≫ snd G Z) ≫ ((λ_ Z).inv ≫ η[G] ▷ Z) ≫ fst G Z =
          ((s.snd ≫ snd G Z) ≫ (λ_ Z).inv ≫ fst (𝟙_ (Over S)) Z) ≫ η[G] := by
            rw [h1]
            exact (Category.assoc _ _ _).symm
        _ = (s.fst ≫ (λ_ W).inv ≫ fst (𝟙_ (Over S)) W) ≫ η[G] := congrArg (· ≫ η[G]) hπ
        _ = s.snd ≫ fst G Z := by
            rw [Category.assoc, ← h2]
            exact hc
    · simp only [Category.assoc, huZsnd, Category.comp_id]
  · intro s m _hm₁ hm₂
    calc m = m ≫ (((λ_ Z).inv ≫ η[G] ▷ Z) ≫ snd G Z) := by
          rw [huZsnd, Category.comp_id]
      _ = (m ≫ ((λ_ Z).inv ≫ η[G] ▷ Z)) ≫ snd G Z := (Category.assoc _ _ _).symm
      _ = s.snd ≫ snd G Z := congrArg (· ≫ snd G Z) hm₂

/-- The multiplication square: pulling `G ◁ i` back along `μ ▷ W` gives the
square with top `(G ⊗ G) ◁ i` and side `μ ▷ Z`. -/
theorem equivariant_mul_square_over (i : Z ⟶ W) :
    IsPullback ((G ⊗ G) ◁ i) (μ[G] ▷ Z) (μ[G] ▷ W) (G ◁ i) := by
  letI : ∀ Q : Over S, Group (Q ⟶ G) := fun _ => Hom.group
  have key (s : PullbackCone (μ[G] ▷ W) (G ◁ i)) :
      (s.fst ≫ fst (G ⊗ G) W ≫ fst G G) * (s.fst ≫ fst (G ⊗ G) W ≫ snd G G) =
        s.snd ≫ fst G Z := by
    have hc := congrArg (fun t => t ≫ fst G W) s.condition
    simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst] at hc
    have hlift : lift (s.fst ≫ fst (G ⊗ G) W ≫ fst G G)
        (s.fst ≫ fst (G ⊗ G) W ≫ snd G G) = s.fst ≫ fst (G ⊗ G) W := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [Hom.mul_def, hlift]
    simpa only [Category.assoc] using hc
  refine ⟨⟨whisker_exchange μ[G] i⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift (lift (s.fst ≫ fst (G ⊗ G) W ≫ fst G G)
      ((s.fst ≫ fst (G ⊗ G) W ≫ fst G G)⁻¹ * (s.snd ≫ fst G Z))) (s.snd ≫ snd G Z)) ?_ ?_ ?_⟩⟩
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst]
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst_assoc, lift_snd]
        rw [← key s, ← mul_assoc, inv_mul_cancel, one_mul]
    · have hc := congrArg (fun t => t ≫ snd G W) s.condition
      simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd] at hc
      simpa only [Category.assoc, whiskerLeft_snd, lift_snd_assoc] using hc.symm
  · intro s
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, ← Hom.mul_def]
      rw [← mul_assoc, mul_inv_cancel, one_mul]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
  · intro s m hm₁ hm₂
    have hfst₁ : m ≫ fst (G ⊗ G) Z ≫ fst G G = s.fst ≫ fst (G ⊗ G) W ≫ fst G G := by
      have hc := congrArg (fun t => t ≫ fst (G ⊗ G) W ≫ fst G G) hm₁
      simpa only [Category.assoc, whiskerLeft_fst_assoc] using hc
    have hfst₂ : m ≫ fst (G ⊗ G) Z ≫ snd G G = s.fst ≫ fst (G ⊗ G) W ≫ snd G G := by
      have hβ : (m ≫ fst (G ⊗ G) Z ≫ fst G G) * (m ≫ fst (G ⊗ G) Z ≫ snd G G) =
          s.snd ≫ fst G Z := by
        have hc := congrArg (fun t => t ≫ fst G Z) hm₂
        simp only [Category.assoc, whiskerRight_fst] at hc
        have hlift : lift (m ≫ fst (G ⊗ G) Z ≫ fst G G) (m ≫ fst (G ⊗ G) Z ≫ snd G G) =
            m ≫ fst (G ⊗ G) Z := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        rw [Hom.mul_def, hlift]
        simpa only [Category.assoc] using hc
      rw [hfst₁] at hβ
      apply mul_left_cancel (a := s.fst ≫ fst (G ⊗ G) W ≫ fst G G)
      rw [hβ, key s]
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simpa only [Category.assoc, lift_fst] using hfst₁
      · simp only [lift_fst, lift_snd, Category.assoc]
        rw [hfst₂, ← key s, ← mul_assoc, inv_mul_cancel, one_mul]
    · have hc := congrArg (fun t => t ≫ snd G Z) hm₂
      simpa only [Category.assoc, whiskerRight_snd, lift_snd] using hc

/-- The iterated-action square: pulling `G ◁ i` back along
`α ≫ (G ◁ smul)` gives the square with top `(G ⊗ G) ◁ i`. -/
theorem equivariant_b_square_over (i : Z ⟶ W) [IsModHom G i] :
    IsPullback ((G ⊗ G) ◁ i) ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z)))
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))) (G ◁ i) :=
  (associator_square_over (G := G) i).paste_vert
    (isPullback_whiskerLeft G (equivariant_smul_square_over (G := G) i))

/-- The right-projection square: pulling `G ◁ i` back along
`α ≫ snd` gives the square with top `(G ⊗ G) ◁ i`. -/
theorem equivariant_r_square_over (i : Z ⟶ W) [IsModHom G i] :
    IsPullback ((G ⊗ G) ◁ i) ((α_ G G Z).hom ≫ snd G (G ⊗ Z))
      ((α_ G G W).hom ≫ snd G (G ⊗ W)) (G ◁ i) := by
  have hsnd2 : IsPullback (G ◁ (G ◁ i)) (snd G (G ⊗ Z)) (snd G (G ⊗ W)) (G ◁ i) := by
    refine ⟨⟨whiskerLeft_snd _ _⟩, ⟨PullbackCone.IsLimit.mk _
      (fun s => lift (s.fst ≫ fst G (G ⊗ W)) s.snd) ?_ ?_ ?_⟩⟩
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simpa using s.condition.symm
    · intro s
      simp
    · intro s m h₁ h₂
      apply CartesianMonoidalCategory.hom_ext
      · simp [← h₁]
      · simpa using h₂
  exact (associator_square_over (G := G) i).paste_vert hsnd2

set_option backward.isDefEq.respectTransparency false in
/-- Abstract pullback computation for the conormal linearization isomorphism:
if `Lc = β_a ≫ β_q⁻¹` is built from the conormal comparisons of two Cartesian
squares over `i₀`, and `ζ` pulls both squares back along a Cartesian square
over `j₀`, then `ζ^*Lc`, conjugated by the pullback-composition comparisons,
composed with the comparison of the `q`-composite square is the comparison of
the `a`-composite square (up to the evident congruences). -/
theorem pullbackLc_comp {X Y X' Y' X'' Y'' : Scheme.{u}} {i₀ : X ⟶ Y} [IsClosedImmersion i₀]
    {j₀ : X' ⟶ Y'} [IsClosedImmersion j₀] {a q : X' ⟶ X} {aY qY : Y' ⟶ Y}
    (sq_a : IsPullback j₀ a aY i₀) (sq_q : IsPullback j₀ q qY i₀)
    [IsIso (Stack.conormalCartesianMap sq_a)] [IsIso (Stack.conormalCartesianMap sq_q)]
    {ζ : X'' ⟶ X'} {ζY : Y'' ⟶ Y'} {j'' : X'' ⟶ Y''} [IsClosedImmersion j'']
    (sq_ζ : IsPullback j'' ζ ζY j₀)
    {gD_a gD_q : X'' ⟶ X} (sq_aD : IsPullback j'' gD_a (ζY ≫ aY) i₀)
    (sq_qD : IsPullback j'' gD_q (ζY ≫ qY) i₀)
    [IsIso (Stack.conormalCartesianMap sq_aD)] [IsIso (Stack.conormalCartesianMap sq_qD)]
    (hg_a : ζ ≫ a = gD_a) (hg_q : ζ ≫ q = gD_q) :
    (Scheme.Modules.pullbackComp ζ a).inv.app i₀.conormal.obj ≫
      (Scheme.Modules.pullback ζ).map
        ((asIso (Stack.conormalCartesianMap sq_a) ≪≫
          (asIso (Stack.conormalCartesianMap sq_q)).symm).hom) ≫
      (Scheme.Modules.pullbackComp ζ q).hom.app i₀.conormal.obj ≫
      (Scheme.Modules.pullbackCongr hg_q).hom.app i₀.conormal.obj ≫
      Stack.conormalCartesianMap sq_qD =
    (Scheme.Modules.pullbackCongr hg_a).hom.app i₀.conormal.obj ≫
      Stack.conormalCartesianMap sq_aD := by
  have h1 := Stack.conormalCartesianMap_pullback_addCompose sq_a sq_aD sq_ζ hg_a
  have h2 := Stack.conormalCartesianMap_pullback_addCompose sq_q sq_qD sq_ζ hg_q
  haveI : IsIso ((Scheme.Modules.pullback ζ).map (Stack.conormalCartesianMap sq_a)) :=
    ((Scheme.Modules.pullback ζ).mapIso (asIso (Stack.conormalCartesianMap sq_a))).isIso_hom
  haveI hcomp1 : IsIso ((Scheme.Modules.pullbackComp ζ a).hom.app i₀.conormal.obj) :=
    ((Scheme.Modules.pullbackComp ζ a).app i₀.conormal.obj).isIso_hom
  haveI hcongr1 : IsIso ((Scheme.Modules.pullbackCongr hg_a).hom.app i₀.conormal.obj) :=
    ((Scheme.Modules.pullbackCongr hg_a).app i₀.conormal.obj).isIso_hom
  haveI : IsIso (Stack.conormalCartesianMap sq_ζ) :=
    (isIso_comp_left_iff ((Scheme.Modules.pullback ζ).map (Stack.conormalCartesianMap sq_a))
      (Stack.conormalCartesianMap sq_ζ)).mp (by
        rw [← h1]
        exact IsIso.comp_isIso' hcomp1 (IsIso.comp_isIso' hcongr1 inferInstance))
  have h2' : (Scheme.Modules.pullbackComp ζ q).hom.app i₀.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hg_q).hom.app i₀.conormal.obj ≫
        Stack.conormalCartesianMap sq_qD =
      (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).hom ≫
        Stack.conormalCartesianMap sq_ζ := h2
  have key : (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).inv ≫
        (Scheme.Modules.pullbackComp ζ q).hom.app i₀.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hg_q).hom.app i₀.conormal.obj ≫
        Stack.conormalCartesianMap sq_qD =
      Stack.conormalCartesianMap sq_ζ := by
    calc (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).inv ≫
          (Scheme.Modules.pullbackComp ζ q).hom.app i₀.conormal.obj ≫
          (Scheme.Modules.pullbackCongr hg_q).hom.app i₀.conormal.obj ≫
          Stack.conormalCartesianMap sq_qD =
        (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).inv ≫
          ((Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).hom ≫
            Stack.conormalCartesianMap sq_ζ) :=
        congrArg _ h2'
      _ = Stack.conormalCartesianMap sq_ζ := by
        have e : (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).inv ≫
            (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).hom =
            𝟙 _ :=
          ((Scheme.Modules.pullback ζ).map_comp _ _).symm.trans
            ((congrArg _ (Iso.inv_hom_id _)).trans ((Scheme.Modules.pullback ζ).map_id _))
        calc (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).inv ≫
              ((Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).hom ≫
                Stack.conormalCartesianMap sq_ζ) =
            ((Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).inv ≫
              (Scheme.Modules.pullback ζ).map (asIso (Stack.conormalCartesianMap sq_q)).hom) ≫
              Stack.conormalCartesianMap sq_ζ := (Category.assoc _ _ _).symm
          _ = Stack.conormalCartesianMap sq_ζ := by rw [e, Category.id_comp]
  calc (Scheme.Modules.pullbackComp ζ a).inv.app i₀.conormal.obj ≫
        (Scheme.Modules.pullback ζ).map
          ((asIso (Stack.conormalCartesianMap sq_a) ≪≫
            (asIso (Stack.conormalCartesianMap sq_q)).symm).hom) ≫
        (Scheme.Modules.pullbackComp ζ q).hom.app i₀.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hg_q).hom.app i₀.conormal.obj ≫
        Stack.conormalCartesianMap sq_qD =
      (Scheme.Modules.pullbackComp ζ a).inv.app i₀.conormal.obj ≫
        (Scheme.Modules.pullback ζ).map (Stack.conormalCartesianMap sq_a) ≫
        Stack.conormalCartesianMap sq_ζ := by
        have e1 : ((asIso (Stack.conormalCartesianMap sq_a) ≪≫
              (asIso (Stack.conormalCartesianMap sq_q)).symm).hom) =
            Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv :=
          rfl
        rw [e1]
        simp only [Functor.map_comp, Category.assoc, key]
    _ = (Scheme.Modules.pullbackComp ζ a).inv.app i₀.conormal.obj ≫
        ((Scheme.Modules.pullbackComp ζ a).hom.app i₀.conormal.obj ≫
          (Scheme.Modules.pullbackCongr hg_a).hom.app i₀.conormal.obj ≫
          Stack.conormalCartesianMap sq_aD) := by
        exact congrArg ((Scheme.Modules.pullbackComp ζ a).inv.app i₀.conormal.obj ≫ ·) h1.symm
      _ = (Scheme.Modules.pullbackCongr hg_a).hom.app i₀.conormal.obj ≫
        Stack.conormalCartesianMap sq_aD := by
        rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- The unit section composed with the action is the identity, in the slice
category. -/
theorem unit_smul_over : ((λ_ Z).inv ≫ η[G] ▷ Z) ≫ ModObj.smul (M := G) (X := Z) = 𝟙 Z := by
  rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]

/-- The unit section composed with the projection is the identity, in the slice
category. -/
theorem unit_snd_over : ((λ_ Z).inv ≫ η[G] ▷ Z) ≫ snd G Z = 𝟙 Z := by
  rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]

/-- Multiplication followed by the action is the iterated action, in the slice
category. -/
theorem mul_smul_over : (μ[G] ▷ Z) ≫ ModObj.smul (M := G) (X := Z) =
    ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))) ≫ ModObj.smul (M := G) (X := Z) := by
  rw [ModObj.mul_smul_self, Category.assoc]

/-- The iterated action followed by the projection is the right projection
followed by the action, in the slice category. -/
theorem smul_snd_over : ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))) ≫ snd G Z =
    ((α_ G G Z).hom ≫ snd G (G ⊗ Z)) ≫ ModObj.smul (M := G) (X := Z) := by
  simp only [Category.assoc, whiskerLeft_snd]

/-- Multiplication followed by the projection is the right projection followed
by the projection, in the slice category. -/
theorem mul_snd_over : (μ[G] ▷ Z) ≫ snd G Z =
    ((α_ G G Z).hom ≫ snd G (G ⊗ Z)) ≫ snd G Z := by
  simp only [Category.assoc, whiskerRight_snd, associator_hom_snd_snd]

/-- Flatness of the iterated action map `α ≫ (G ◁ smul)` on `W`, as a
morphism of schemes: it is the base change of the flat action map. -/
theorem flat_bW_aux {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W) [IsModHom G i] :
    Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left) := by
  haveI : Flat (ModObj.smul (M := G) (X := W)).left :=
    (equivariantActionSquares (G := G) i).2.2.2
  rw [Over.comp_left]
  haveI : Flat (G ◁ ModObj.smul (M := G) (X := W)).left := by
    rw [Over.whiskerLeft_left]
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (Stacks.Hilbert.isPullback_pullback_map_snd G.hom W.hom (G ⊗ W).hom
        (ModObj.smul (M := G) (X := W)).left (ModObj.smul (M := G) (X := W)).w.symm
        (by simp) (by rw [Category.comp_id]; exact (ModObj.smul (M := G) (X := W)).w.symm)).flip
      (by infer_instance)
  haveI : Flat (α_ G G W).hom.left := Flat.instOfIsOpenImmersion _
  infer_instance


set_option backward.isDefEq.respectTransparency false in
/-- The unit law for the conormal linearization isomorphism. -/
theorem equivariantConormalPullbackIso_unit {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i] :
    (let a := (ModObj.smul (M := G) (X := Z)).left
     let q := (snd G Z).left
     let u := ((λ_ Z).inv ≫ η[G] ▷ Z).left
     let hua : u ≫ a = 𝟙 Z.left := congrArg (fun f : (Z ⟶ Z) => f.left) (unit_smul_over (S := S) (G := G) (Z := Z))
     let huq : u ≫ q = 𝟙 Z.left := by
       show ((λ_ Z).inv ≫ η[G] ▷ Z).left ≫ (snd G Z).left = 𝟙 Z.left
       rw [← Over.comp_left]
       have h := unit_snd_over (S := S) (G := G) (Z := Z)
       exact congrArg (fun f : (Z ⟶ Z) => f.left) h
     (Scheme.Modules.pullbackId Z.left).inv.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackCongr hua.symm).hom.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackComp u a).inv.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullback u).map (equivariantConormalPullbackIso (G := G) i).hom ≫
       (Scheme.Modules.pullbackComp u q).hom.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackCongr huq).hom.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj =
         𝟙 (Scheme.Hom.conormal i.left).obj) := by
  obtain ⟨sq_q, sq_a, hflat_qW, hflat_aW⟩ := equivariantActionSquares (G := G) i
  haveI : Flat (snd G W).left := hflat_qW
  haveI : Flat (ModObj.smul (M := G) (X := W)).left := hflat_aW
  haveI : IsClosedImmersion (G ◁ i).left :=
    MorphismProperty.of_isPullback sq_q.flip inferInstance
  haveI : IsIso (Stack.conormalCartesianMap sq_q) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq_q
  haveI : IsIso (Stack.conormalCartesianMap sq_a) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq_a
  have sq_u : IsPullback i.left ((λ_ Z).inv ≫ η[G] ▷ Z).left
      ((λ_ W).inv ≫ η[G] ▷ W).left (G ◁ i).left :=
    (equivariant_unit_square_over (G := G) i).map (Over.forget S)
  have sq_m : IsPullback ((G ⊗ G) ◁ i).left (μ[G] ▷ Z).left (μ[G] ▷ W).left (G ◁ i).left :=
    (equivariant_mul_square_over (G := G) i).map (Over.forget S)
  have sq_b : IsPullback ((G ⊗ G) ◁ i).left
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left (G ◁ i).left :=
    (equivariant_b_square_over (G := G) i).map (Over.forget S)
  have sq_r : IsPullback ((G ⊗ G) ◁ i).left ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left (G ◁ i).left :=
    (equivariant_r_square_over (G := G) i).map (Over.forget S)
  haveI : IsClosedImmersion ((G ⊗ G) ◁ i).left :=
    MorphismProperty.of_isPullback sq_m.flip inferInstance
  have hFlat_bW : Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left) :=
    flat_bW_aux i
  have hFlat_rW : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left) := by
    rw [Over.comp_left]
    haveI : Flat (α_ G G W).hom.left := Flat.instOfIsOpenImmersion _
    haveI : Flat (snd G (G ⊗ W)).left := by
      change Flat (pullback.snd G.hom (G ⊗ W).hom)
      infer_instance
    infer_instance
  haveI := hFlat_bW
  haveI := hFlat_rW
  have huaZ : ((λ_ Z).inv ≫ η[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left =
      𝟙 Z.left := congrArg (fun f : (Z ⟶ Z) => f.left) (unit_smul_over (S := S) (G := G) (Z := Z))
  have huqZ : ((λ_ Z).inv ≫ η[G] ▷ Z).left ≫ (snd G Z).left = 𝟙 Z.left :=
    by have h := unit_snd_over (S := S) (G := G) (Z := Z); exact congrArg (fun f : (Z ⟶ Z) => f.left) h
  have huaW : ((λ_ W).inv ≫ η[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left =
      𝟙 W.left := congrArg (fun f : (W ⟶ W) => f.left) (unit_smul_over (S := S) (G := G) (Z := W))
  have huqW : ((λ_ W).inv ≫ η[G] ▷ W).left ≫ (snd G W).left = 𝟙 W.left :=
    by have h := unit_snd_over (S := S) (G := G) (Z := W); exact congrArg (fun f : (W ⟶ W) => f.left) h
  have hmaZ : (μ[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left =
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫
        (ModObj.smul (M := G) (X := Z)).left :=
    congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) (mul_smul_over (S := S) (G := G) (Z := Z))
  have hbqZ : ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (ModObj.smul (M := G) (X := Z)).left :=
    by have h := smul_snd_over (S := S) (G := G) (Z := Z); exact congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) h
  have hmqZ : (μ[G] ▷ Z).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left :=
    by have h := mul_snd_over (S := S) (G := G) (Z := Z); exact congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) h
  have hmaW : (μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left =
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (ModObj.smul (M := G) (X := W)).left :=
    congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) (mul_smul_over (S := S) (G := G) (Z := W))
  have hbqW : ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (ModObj.smul (M := G) (X := W)).left :=
    by have h := smul_snd_over (S := S) (G := G) (Z := W); exact congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) h
  have hmqW : (μ[G] ▷ W).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left :=
    by have h := mul_snd_over (S := S) (G := G) (Z := W); exact congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) h
  have sq_ua := sq_u.paste_vert sq_a
  have sq_uq := sq_u.paste_vert sq_q
  have sq_ma := sq_m.paste_vert sq_a
  have sq_mq := sq_m.paste_vert sq_q
  have sq_ba := sq_b.paste_vert sq_a
  have sq_bq := sq_b.paste_vert sq_q
  have sq_ra := sq_r.paste_vert sq_a
  have sq_rq := sq_r.paste_vert sq_q
  haveI : IsIso (Stack.conormalCartesianMap sq_ua) := by
    haveI : Flat (((λ_ W).inv ≫ η[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left) := by
      rw [huaW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_ua
  haveI : IsIso (Stack.conormalCartesianMap sq_uq) := by
    haveI : Flat (((λ_ W).inv ≫ η[G] ▷ W).left ≫ (snd G W).left) := by
      rw [huqW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_uq
  haveI : IsIso (Stack.conormalCartesianMap sq_ma) := by
    haveI : Flat ((μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left) := by
      rw [hmaW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_ma
  haveI : IsIso (Stack.conormalCartesianMap sq_mq) := by
    haveI : Flat ((μ[G] ▷ W).left ≫ (snd G W).left) := by
      rw [hmqW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_mq
  haveI : IsIso (Stack.conormalCartesianMap sq_ba) := by
    haveI : Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (ModObj.smul (M := G) (X := W)).left) := by infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_ba
  haveI : IsIso (Stack.conormalCartesianMap sq_bq) := by
    haveI : Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (snd G W).left) := by
      rw [hbqW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_bq
  haveI : IsIso (Stack.conormalCartesianMap sq_ra) := by
    haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫
        (ModObj.smul (M := G) (X := W)).left) := by infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_ra
  haveI : IsIso (Stack.conormalCartesianMap sq_rq) := by
    haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left) := by
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_rq
  have hLcHom : (equivariantConormalPullbackIso (G := G) i).hom =
      Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
    have h := equivariantConormalPullbackIso_hom_comp i sq_a sq_q
    calc (equivariantConormalPullbackIso (G := G) i).hom =
          (equivariantConormalPullbackIso (G := G) i).hom ≫
            (Stack.conormalCartesianMap sq_q ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) := by
          show (equivariantConormalPullbackIso (G := G) i).hom =
            (equivariantConormalPullbackIso (G := G) i).hom ≫
              ((asIso (Stack.conormalCartesianMap sq_q)).hom ≫
                (asIso (Stack.conormalCartesianMap sq_q)).inv)
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = ((equivariantConormalPullbackIso (G := G) i).hom ≫
          Stack.conormalCartesianMap sq_q) ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv :=
        (Category.assoc _ _ _).symm
      _ = Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
          rw [h]
  have hcongr : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app M =
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) h) := by
    intro X Y f g h M
    subst h
    simp [Scheme.Modules.pullbackCongr]
  have hId : ∀ {X : Scheme.{u}} (h : 𝟙 X = 𝟙 X) (M : X.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app M = 𝟙 ((Scheme.Modules.pullback (𝟙 X)).obj M) := by
    intro X h M
    rw [hcongr]
    exact eqToHom_refl _ _
  have hLc_u := pullbackLc_comp sq_a sq_q sq_u sq_ua sq_uq rfl rfl
  have hLc_m := pullbackLc_comp sq_a sq_q sq_m sq_ma sq_mq rfl rfl
  have hLc_b := pullbackLc_comp sq_a sq_q sq_b sq_ba sq_bq rfl rfl
  have hLc_r := pullbackLc_comp sq_a sq_q sq_r sq_ra sq_rq rfl rfl
  have hcongr1 : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M =
        𝟙 ((Scheme.Modules.pullback f).obj M) := by
    intro X Y f M
    simp [Scheme.Modules.pullbackCongr]
  simp only [hcongr1, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.id_comp] at hLc_u hLc_m hLc_b hLc_r
  dsimp only
  rw [hLcHom]
  have hβ : (Scheme.Modules.pullbackCongr (huaZ.trans huqZ.symm)).hom.app
        (Scheme.Hom.conormal i.left).obj ≫ Stack.conormalCartesianMap sq_uq =
      Stack.conormalCartesianMap sq_ua :=
    conormalCartesianMap_congr sq_ua sq_uq (huaZ.trans huqZ.symm) (huaW.trans huqW.symm)
  have hcancel : (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
        (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) ≫
      (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
        (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj =
    (Scheme.Modules.pullbackCongr (huaZ.trans huqZ.symm)).hom.app
      (Scheme.Hom.conormal i.left).obj := by
    haveI : Mono (Stack.conormalCartesianMap sq_uq) :=
      IsIso.mono_of_iso _
    apply (cancel_mono (Stack.conormalCartesianMap sq_uq)).mp
    have hexp : (Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
          (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) =
        (Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
            (Stack.conormalCartesianMap sq_a) ≫
          inv ((Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
            (Stack.conormalCartesianMap sq_q)) :=
      ((Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map_comp _ _).trans (congrArg (fun x => (Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map (Stack.conormalCartesianMap sq_a) ≫ x) ((Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map_inv (Stack.conormalCartesianMap sq_q)))
    calc ((Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
          (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) ≫
        (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj) ≫
        Stack.conormalCartesianMap sq_uq =
      (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
        ((Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
            (Stack.conormalCartesianMap sq_a) ≫
          inv ((Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
            (Stack.conormalCartesianMap sq_q))) ≫
        (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj ≫
        Stack.conormalCartesianMap sq_uq := by simp only [hexp, Category.assoc]
    _ = (Scheme.Modules.pullbackCongr (huaZ.trans huqZ.symm)).hom.app
          (Scheme.Hom.conormal i.left).obj ≫ Stack.conormalCartesianMap sq_uq := by
        simp only [← Functor.map_inv, ← Functor.map_comp, Category.assoc]
        rw [hβ]
        exact hLc_u
  calc (Scheme.Modules.pullbackId Z.left).inv.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackCongr huaZ.symm).hom.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
          (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) ≫
        (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj =
      (Scheme.Modules.pullbackId Z.left).inv.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackCongr huaZ.symm).hom.app (Scheme.Hom.conormal i.left).obj ≫
        ((Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
          (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) ≫
        (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
          (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj) ≫
        (Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj := by
        rw [← Category.assoc ((Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
              (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv))
            ((Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
              (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj)
            ((Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
              (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj),
          ← Category.assoc ((Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
              (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj)
            ((Scheme.Modules.pullback ((λ_ Z).inv ≫ η[G] ▷ Z).left).map
              (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) ≫
              (Scheme.Modules.pullbackComp ((λ_ Z).inv ≫ η[G] ▷ Z).left
                (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj)
            ((Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
              (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj)]
    _ = (Scheme.Modules.pullbackId Z.left).inv.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackCongr huaZ.symm).hom.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackCongr (huaZ.trans huqZ.symm)).hom.app
          (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
        (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj := by
        exact congrArg (fun t => (Scheme.Modules.pullbackId Z.left).inv.app (Scheme.Hom.conormal i.left).obj ≫
          (Scheme.Modules.pullbackCongr huaZ.symm).hom.app (Scheme.Hom.conormal i.left).obj ≫ t ≫
          (Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
          (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj) hcancel
    _ = 𝟙 (Scheme.Hom.conormal i.left).obj := by
        rw [← Category.assoc ((Scheme.Modules.pullbackCongr huaZ.symm).hom.app (Scheme.Hom.conormal i.left).obj)
              ((Scheme.Modules.pullbackCongr (huaZ.trans huqZ.symm)).hom.app (Scheme.Hom.conormal i.left).obj)
              ((Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
                (Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj),
            pullbackCongr_hom_app_trans,
            ← Category.assoc ((Scheme.Modules.pullbackCongr (huaZ.symm.trans (huaZ.trans huqZ.symm))).hom.app (Scheme.Hom.conormal i.left).obj)
              ((Scheme.Modules.pullbackCongr huqZ).hom.app (Scheme.Hom.conormal i.left).obj)
              ((Scheme.Modules.pullbackId Z.left).hom.app (Scheme.Hom.conormal i.left).obj),
            pullbackCongr_hom_app_trans, hId]
        simp only [Category.id_comp]
        exact Iso.inv_hom_id_app (Scheme.Modules.pullbackId Z.left) _

set_option backward.isDefEq.respectTransparency false in
/-- Left cocycle computation for the conormal linearization: the
`m`-pullback form of the cocycle law, composed with the right-projection
composite comparison, is the action composite comparison. -/
theorem conormalLc_cocycle_left {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    [IsClosedImmersion (G ◁ i).left] [IsClosedImmersion ((G ⊗ G) ◁ i).left]
    (sq_m : IsPullback ((G ⊗ G) ◁ i).left (μ[G] ▷ Z).left (μ[G] ▷ W).left (G ◁ i).left)
    (sq_a : IsPullback (G ◁ i).left (ModObj.smul (M := G) (X := Z)).left
      (ModObj.smul (M := G) (X := W)).left i.left)
    (sq_q : IsPullback (G ◁ i).left (snd G Z).left (snd G W).left i.left)
    (sq_ma : IsPullback ((G ⊗ G) ◁ i).left
      ((μ[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left)
      ((μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left) i.left)
    (sq_mq : IsPullback ((G ⊗ G) ◁ i).left ((μ[G] ▷ Z).left ≫ (snd G Z).left)
      ((μ[G] ▷ W).left ≫ (snd G W).left) i.left)
    (sq_rq : IsPullback ((G ⊗ G) ◁ i).left
      (((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left)
      (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left) i.left)
    [IsIso (Stack.conormalCartesianMap sq_a)] [IsIso (Stack.conormalCartesianMap sq_q)]
    (hmqZ : (μ[G] ▷ Z).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left)
    (hmqW : (μ[G] ▷ W).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left)
    (hmaW : (μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left =
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (ModObj.smul (M := G) (X := W)).left)
    (hβmq : (Scheme.Modules.pullbackCongr hmqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_rq = Stack.conormalCartesianMap sq_mq) :
    ((Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (ModObj.smul (M := G) (X := Z)).left).inv.app
        (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback (μ[G] ▷ Z).left).map
        (equivariantConormalPullbackIso (G := G) i).hom ≫
      (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (snd G Z).left).hom.app
        (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackCongr hmqZ).hom.app (Scheme.Hom.conormal i.left).obj) ≫
      Stack.conormalCartesianMap sq_rq =
    Stack.conormalCartesianMap sq_ma := by
  haveI : Flat (ModObj.smul (M := G) (X := W)).left :=
    (equivariantActionSquares (G := G) i).2.2.2
  haveI : Flat (snd G W).left := (equivariantActionSquares (G := G) i).2.2.1
  haveI hFlat_bW : Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left) :=
    flat_bW_aux i
  haveI hFlat_rW : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left) := by
    rw [Over.comp_left]
    haveI : Flat (α_ G G W).hom.left := Flat.instOfIsOpenImmersion _
    haveI : Flat (snd G (G ⊗ W)).left := by
      change Flat (pullback.snd G.hom (G ⊗ W).hom)
      infer_instance
    infer_instance
  haveI : IsIso (Stack.conormalCartesianMap sq_ma) := by
    haveI : Flat ((μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left) := by
      rw [hmaW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_ma
  haveI : IsIso (Stack.conormalCartesianMap sq_mq) := by
    haveI : Flat ((μ[G] ▷ W).left ≫ (snd G W).left) := by
      rw [hmqW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_mq
  haveI : IsIso (Stack.conormalCartesianMap sq_rq) := by
    haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left) := by
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_rq
  have hLc_m := pullbackLc_comp sq_a sq_q sq_m sq_ma sq_mq rfl rfl
  have hcongr1 : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M =
        𝟙 ((Scheme.Modules.pullback f).obj M) := by
    intro X Y f M
    simp [Scheme.Modules.pullbackCongr]
  simp only [hcongr1, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.id_comp] at hLc_m
  have hLcHom : (equivariantConormalPullbackIso (G := G) i).hom =
      Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
    have h := equivariantConormalPullbackIso_hom_comp i sq_a sq_q
    calc (equivariantConormalPullbackIso (G := G) i).hom =
          (equivariantConormalPullbackIso (G := G) i).hom ≫
            (Stack.conormalCartesianMap sq_q ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) := by
          show (equivariantConormalPullbackIso (G := G) i).hom =
            (equivariantConormalPullbackIso (G := G) i).hom ≫
              ((asIso (Stack.conormalCartesianMap sq_q)).hom ≫
                (asIso (Stack.conormalCartesianMap sq_q)).inv)
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = ((equivariantConormalPullbackIso (G := G) i).hom ≫
          Stack.conormalCartesianMap sq_q) ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv :=
        (Category.assoc _ _ _).symm
      _ = Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
          rw [h]
  rw [hLcHom]
  calc ((Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (ModObj.smul (M := G) (X := Z)).left).inv.app
        (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback (μ[G] ▷ Z).left).map
        (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) ≫
      (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (snd G Z).left).hom.app
        (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackCongr hmqZ).hom.app (Scheme.Hom.conormal i.left).obj) ≫
      Stack.conormalCartesianMap sq_rq =
    (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (ModObj.smul (M := G) (X := Z)).left).inv.app
        (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback (μ[G] ▷ Z).left).map
        (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) ≫
      (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (snd G Z).left).hom.app
        (Scheme.Hom.conormal i.left).obj ≫ Stack.conormalCartesianMap sq_mq := by rw [Category.assoc, Category.assoc, Category.assoc, hβmq]
    _ = (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (ModObj.smul (M := G) (X := Z)).left).inv.app
          (Scheme.Hom.conormal i.left).obj ≫
        ((Scheme.Modules.pullback (μ[G] ▷ Z).left).map (Stack.conormalCartesianMap sq_a) ≫
          inv ((Scheme.Modules.pullback (μ[G] ▷ Z).left).map (Stack.conormalCartesianMap sq_q))) ≫
        (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (snd G Z).left).hom.app
          (Scheme.Hom.conormal i.left).obj ≫ Stack.conormalCartesianMap sq_mq := by
      rw [show (Scheme.Modules.pullback (μ[G] ▷ Z).left).map
            (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) =
          (Scheme.Modules.pullback (μ[G] ▷ Z).left).map (Stack.conormalCartesianMap sq_a) ≫
            inv ((Scheme.Modules.pullback (μ[G] ▷ Z).left).map
              (Stack.conormalCartesianMap sq_q)) from
        ((Scheme.Modules.pullback (μ[G] ▷ Z).left).map_comp _ _).trans
          (congrArg (fun x => (Scheme.Modules.pullback (μ[G] ▷ Z).left).map (Stack.conormalCartesianMap sq_a) ≫ x) ((Scheme.Modules.pullback (μ[G] ▷ Z).left).map_inv (Stack.conormalCartesianMap sq_q)))]
    _ = Stack.conormalCartesianMap sq_ma := by
      simp only [← Functor.map_inv, ← Functor.map_comp, Category.assoc]
      exact hLc_m

set_option backward.isDefEq.respectTransparency false in
/-- Right cocycle computation for the conormal linearization: the
two-step pullback form, composed with the right-projection composite
comparison, is the action composite comparison. -/
theorem conormalLc_cocycle_right {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    [IsClosedImmersion (G ◁ i).left] [IsClosedImmersion ((G ⊗ G) ◁ i).left]
    (sq_b : IsPullback ((G ⊗ G) ◁ i).left
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left (G ◁ i).left)
    (sq_r : IsPullback ((G ⊗ G) ◁ i).left ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left (G ◁ i).left)
    (sq_a : IsPullback (G ◁ i).left (ModObj.smul (M := G) (X := Z)).left
      (ModObj.smul (M := G) (X := W)).left i.left)
    (sq_q : IsPullback (G ◁ i).left (snd G Z).left (snd G W).left i.left)
    (sq_ba : IsPullback ((G ⊗ G) ◁ i).left
      (((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫
        (ModObj.smul (M := G) (X := Z)).left)
      (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (ModObj.smul (M := G) (X := W)).left) i.left)
    (sq_bq : IsPullback ((G ⊗ G) ◁ i).left
      (((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left)
      (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫ (snd G W).left) i.left)
    (sq_ra : IsPullback ((G ⊗ G) ◁ i).left
      (((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (ModObj.smul (M := G) (X := Z)).left)
      (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (ModObj.smul (M := G) (X := W)).left) i.left)
    (sq_rq : IsPullback ((G ⊗ G) ◁ i).left
      (((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left)
      (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left) i.left)
    (sq_ma : IsPullback ((G ⊗ G) ◁ i).left
      ((μ[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left)
      ((μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left) i.left)
    [IsIso (Stack.conormalCartesianMap sq_a)] [IsIso (Stack.conormalCartesianMap sq_q)]
    (hbqZ : ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (ModObj.smul (M := G) (X := Z)).left)
    (hbqW : ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (ModObj.smul (M := G) (X := W)).left)
    (hmaZ : (μ[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left =
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫
        (ModObj.smul (M := G) (X := Z)).left)
    (hβbq : (Scheme.Modules.pullbackCongr hbqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_ra = Stack.conormalCartesianMap sq_bq)
    (hβma : (Scheme.Modules.pullbackCongr hmaZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_ba = Stack.conormalCartesianMap sq_ma) :
    ((Scheme.Modules.pullbackCongr hmaZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map
        (equivariantConormalPullbackIso (G := G) i).hom ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
        (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackCongr hbqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map
        (equivariantConormalPullbackIso (G := G) i).hom ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
        (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj) ≫
      Stack.conormalCartesianMap sq_rq =
    Stack.conormalCartesianMap sq_ma := by
  haveI : Flat (ModObj.smul (M := G) (X := W)).left :=
    (equivariantActionSquares (G := G) i).2.2.2
  haveI : Flat (snd G W).left := (equivariantActionSquares (G := G) i).2.2.1
  haveI hFlat_bW : Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left) :=
    flat_bW_aux i
  haveI hFlat_rW : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left) := by
    rw [Over.comp_left]
    haveI : Flat (α_ G G W).hom.left := Flat.instOfIsOpenImmersion _
    haveI : Flat (snd G (G ⊗ W)).left := by
      change Flat (pullback.snd G.hom (G ⊗ W).hom)
      infer_instance
    infer_instance
  haveI : IsIso (Stack.conormalCartesianMap sq_ba) := by
    haveI : Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (ModObj.smul (M := G) (X := W)).left) := by
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_ba
  haveI : IsIso (Stack.conormalCartesianMap sq_bq) := by
    haveI : Flat (((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (snd G W).left) := by
      rw [hbqW]
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_bq
  haveI : IsIso (Stack.conormalCartesianMap sq_ra) := by
    haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫
        (ModObj.smul (M := G) (X := W)).left) := by
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_ra
  haveI : IsIso (Stack.conormalCartesianMap sq_rq) := by
    haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left) := by
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_rq
  have hLc_b := pullbackLc_comp sq_a sq_q sq_b sq_ba sq_bq rfl rfl
  have hLc_r := pullbackLc_comp sq_a sq_q sq_r sq_ra sq_rq rfl rfl
  have hcongr1 : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr (rfl : f = f)).hom.app M =
        𝟙 ((Scheme.Modules.pullback f).obj M) := by
    intro X Y f M
    simp [Scheme.Modules.pullbackCongr]
  simp only [hcongr1, Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.id_comp] at hLc_b hLc_r
  have hLcHom : (equivariantConormalPullbackIso (G := G) i).hom =
      Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
    have h := equivariantConormalPullbackIso_hom_comp i sq_a sq_q
    calc (equivariantConormalPullbackIso (G := G) i).hom =
          (equivariantConormalPullbackIso (G := G) i).hom ≫
            (Stack.conormalCartesianMap sq_q ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) := by
          show (equivariantConormalPullbackIso (G := G) i).hom =
            (equivariantConormalPullbackIso (G := G) i).hom ≫
              ((asIso (Stack.conormalCartesianMap sq_q)).hom ≫
                (asIso (Stack.conormalCartesianMap sq_q)).inv)
          rw [Iso.hom_inv_id, Category.comp_id]
      _ = ((equivariantConormalPullbackIso (G := G) i).hom ≫
          Stack.conormalCartesianMap sq_q) ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv :=
        (Category.assoc _ _ _).symm
      _ = Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
          rw [h]
  rw [hLcHom]
  have hexp_b : (Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map
        (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) =
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map
          (Stack.conormalCartesianMap sq_a) ≫
        inv ((Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map
          (Stack.conormalCartesianMap sq_q)) :=
    ((Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map_comp _ _).trans
      (congrArg (fun x => (Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map (Stack.conormalCartesianMap sq_a) ≫ x) ((Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map_inv (Stack.conormalCartesianMap sq_q)))
  have hexp_r : (Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map
        (Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) =
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map
          (Stack.conormalCartesianMap sq_a) ≫
        inv ((Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map
          (Stack.conormalCartesianMap sq_q)) :=
    ((Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map_comp _ _).trans
      (congrArg (fun x => (Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map (Stack.conormalCartesianMap sq_a) ≫ x) ((Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map_inv (Stack.conormalCartesianMap sq_q)))
  simp only [Category.assoc]
  rw [hLc_r, hβbq, hLc_b, hβma]

/-- Aux cocycle assembly in concrete form, with the congruence proofs as
parameters. -/
theorem equivariantConormalPullbackIso_cocycle_aux {S : Scheme.{u}} {G : Over S} [GrpObj G] [Flat G.hom]
    {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i]
    (hmqZ : (μ[G] ▷ Z).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left)
    (hbqZ : ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (ModObj.smul (M := G) (X := Z)).left)
    (hmaZ : (μ[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left =
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫
        (ModObj.smul (M := G) (X := Z)).left) :
    (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (ModObj.smul (M := G) (X := Z)).left).inv.app
        (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback (μ[G] ▷ Z).left).map (equivariantConormalPullbackIso (G := G) i).hom ≫
      (Scheme.Modules.pullbackComp (μ[G] ▷ Z).left (snd G Z).left).hom.app
        (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackCongr hmqZ).hom.app (Scheme.Hom.conormal i.left).obj =
    (Scheme.Modules.pullbackCongr hmaZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left).map
        (equivariantConormalPullbackIso (G := G) i).hom ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
        (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackCongr hbqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
        (ModObj.smul (M := G) (X := Z)).left).inv.app (Scheme.Hom.conormal i.left).obj ≫
      (Scheme.Modules.pullback ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left).map
        (equivariantConormalPullbackIso (G := G) i).hom ≫
      (Scheme.Modules.pullbackComp ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
        (snd G Z).left).hom.app (Scheme.Hom.conormal i.left).obj := by
  obtain ⟨sq_q, sq_a, hflat_qW, hflat_aW⟩ := equivariantActionSquares (G := G) i
  haveI : Flat (snd G W).left := hflat_qW
  haveI : Flat (ModObj.smul (M := G) (X := W)).left := hflat_aW
  haveI : IsClosedImmersion (G ◁ i).left :=
    MorphismProperty.of_isPullback sq_q.flip inferInstance
  haveI : IsIso (Stack.conormalCartesianMap sq_q) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq_q
  haveI : IsIso (Stack.conormalCartesianMap sq_a) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq_a
  have sq_m : IsPullback ((G ⊗ G) ◁ i).left (μ[G] ▷ Z).left (μ[G] ▷ W).left (G ◁ i).left :=
    (equivariant_mul_square_over (G := G) i).map (Over.forget S)
  have sq_b : IsPullback ((G ⊗ G) ◁ i).left
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left (G ◁ i).left :=
    (equivariant_b_square_over (G := G) i).map (Over.forget S)
  have sq_r : IsPullback ((G ⊗ G) ◁ i).left ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left (G ◁ i).left :=
    (equivariant_r_square_over (G := G) i).map (Over.forget S)
  haveI : IsClosedImmersion ((G ⊗ G) ◁ i).left :=
    MorphismProperty.of_isPullback sq_m.flip inferInstance
  have hmaW : (μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left =
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (ModObj.smul (M := G) (X := W)).left :=
    congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) (mul_smul_over (S := S) (G := G) (Z := W))
  have hbqW : ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (ModObj.smul (M := G) (X := W)).left :=
    by have h := smul_snd_over (S := S) (G := G) (Z := W); exact congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) h
  have hmqW : (μ[G] ▷ W).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left :=
    by have h := mul_snd_over (S := S) (G := G) (Z := W); exact congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) h
  have sq_ma := sq_m.paste_vert sq_a
  have sq_mq := sq_m.paste_vert sq_q
  have sq_ba := sq_b.paste_vert sq_a
  have sq_bq := sq_b.paste_vert sq_q
  have sq_ra := sq_r.paste_vert sq_a
  have sq_rq := sq_r.paste_vert sq_q
  have hβma : (Scheme.Modules.pullbackCongr hmaZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_ba = Stack.conormalCartesianMap sq_ma :=
    conormalCartesianMap_congr sq_ma sq_ba hmaZ hmaW
  have hβbq : (Scheme.Modules.pullbackCongr hbqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_ra = Stack.conormalCartesianMap sq_bq :=
    conormalCartesianMap_congr sq_bq sq_ra hbqZ hbqW
  have hβmq : (Scheme.Modules.pullbackCongr hmqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_rq = Stack.conormalCartesianMap sq_mq :=
    conormalCartesianMap_congr sq_mq sq_rq hmqZ hmqW
  haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left) := by
    rw [Over.comp_left]
    haveI : Flat (α_ G G W).hom.left := Flat.instOfIsOpenImmersion _
    haveI : Flat (snd G (G ⊗ W)).left := by
      change Flat (pullback.snd G.hom (G ⊗ W).hom)
      infer_instance
    infer_instance
  haveI : IsIso (Stack.conormalCartesianMap sq_rq) := by
    haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left) := by
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_rq
  haveI : Mono (Stack.conormalCartesianMap sq_rq) :=
    IsIso.mono_of_iso _
  refine (cancel_mono (Stack.conormalCartesianMap sq_rq)).mp ?_
  exact (conormalLc_cocycle_left i sq_m sq_a sq_q sq_ma sq_mq sq_rq hmqZ hmqW hmaW hβmq).trans
    (conormalLc_cocycle_right i sq_b sq_r sq_a sq_q sq_ba sq_bq sq_ra sq_rq sq_ma hbqZ hbqW hmaZ hβbq hβma).symm

/-- The cocycle law for the conormal linearization isomorphism. -/
theorem equivariantConormalPullbackIso_cocycle {S : Scheme.{u}} {G : Over S} [GrpObj G]
    [Flat G.hom] {Z W : Over S} [ModObj G Z] [ModObj G W] (i : Z ⟶ W)
    [IsClosedImmersion i.left] [IsModHom G i] :
    (let a := (ModObj.smul (M := G) (X := Z)).left
     let q := (snd G Z).left
     let m := (μ[G] ▷ Z).left
     let b := ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
     let r := ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
     let hma : m ≫ a = b ≫ a := congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) (mul_smul_over (S := S) (G := G) (Z := Z))
     let hbq : b ≫ q = r ≫ a := by
       show ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
         ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (ModObj.smul (M := G) (X := Z)).left
       rw [← Over.comp_left, ← Over.comp_left]
       have h := smul_snd_over (S := S) (G := G) (Z := Z)
       exact congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) h
     let hmq : m ≫ q = r ≫ q := by
       show (μ[G] ▷ Z).left ≫ (snd G Z).left =
         ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left
       rw [← Over.comp_left, ← Over.comp_left]
       have h := mul_snd_over (S := S) (G := G) (Z := Z)
       exact congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) h
     (Scheme.Modules.pullbackComp m a).inv.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullback m).map (equivariantConormalPullbackIso (G := G) i).hom ≫
       (Scheme.Modules.pullbackComp m q).hom.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackCongr hmq).hom.app (Scheme.Hom.conormal i.left).obj =
     (Scheme.Modules.pullbackCongr hma).hom.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackComp b a).inv.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullback b).map (equivariantConormalPullbackIso (G := G) i).hom ≫
       (Scheme.Modules.pullbackComp b q).hom.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackCongr hbq).hom.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullbackComp r a).inv.app (Scheme.Hom.conormal i.left).obj ≫
       (Scheme.Modules.pullback r).map (equivariantConormalPullbackIso (G := G) i).hom ≫
       (Scheme.Modules.pullbackComp r q).hom.app (Scheme.Hom.conormal i.left).obj) := by
  obtain ⟨sq_q, sq_a, hflat_qW, hflat_aW⟩ := equivariantActionSquares (G := G) i
  haveI : Flat (snd G W).left := hflat_qW
  haveI : Flat (ModObj.smul (M := G) (X := W)).left := hflat_aW
  haveI : IsClosedImmersion (G ◁ i).left :=
    MorphismProperty.of_isPullback sq_q.flip inferInstance
  haveI : IsIso (Stack.conormalCartesianMap sq_q) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq_q
  haveI : IsIso (Stack.conormalCartesianMap sq_a) :=
    Stack.relativeAmbientDifferenceFlatConormalIso sq_a
  have sq_m : IsPullback ((G ⊗ G) ◁ i).left (μ[G] ▷ Z).left (μ[G] ▷ W).left (G ◁ i).left :=
    (equivariant_mul_square_over (G := G) i).map (Over.forget S)
  have sq_b : IsPullback ((G ⊗ G) ◁ i).left
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left (G ◁ i).left :=
    (equivariant_b_square_over (G := G) i).map (Over.forget S)
  have sq_r : IsPullback ((G ⊗ G) ◁ i).left ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left (G ◁ i).left :=
    (equivariant_r_square_over (G := G) i).map (Over.forget S)
  haveI : IsClosedImmersion ((G ⊗ G) ◁ i).left :=
    MorphismProperty.of_isPullback sq_m.flip inferInstance
  have hmaZ : (μ[G] ▷ Z).left ≫ (ModObj.smul (M := G) (X := Z)).left =
      ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫
        (ModObj.smul (M := G) (X := Z)).left :=
    congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) (mul_smul_over (S := S) (G := G) (Z := Z))
  have hbqZ : ((α_ G G Z).hom ≫ (G ◁ ModObj.smul (M := G) (X := Z))).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (ModObj.smul (M := G) (X := Z)).left := by
    rw [← Over.comp_left, ← Over.comp_left]
    have h := smul_snd_over (S := S) (G := G) (Z := Z)
    exact congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) h
  have hmqZ : (μ[G] ▷ Z).left ≫ (snd G Z).left =
      ((α_ G G Z).hom ≫ snd G (G ⊗ Z)).left ≫ (snd G Z).left := by
    rw [← Over.comp_left, ← Over.comp_left]
    have h := mul_snd_over (S := S) (G := G) (Z := Z)
    exact congrArg (fun f : ((G ⊗ G) ⊗ Z ⟶ Z) => f.left) h
  have hmaW : (μ[G] ▷ W).left ≫ (ModObj.smul (M := G) (X := W)).left =
      ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫
        (ModObj.smul (M := G) (X := W)).left :=
    congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) (mul_smul_over (S := S) (G := G) (Z := W))
  have hbqW : ((α_ G G W).hom ≫ (G ◁ ModObj.smul (M := G) (X := W))).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (ModObj.smul (M := G) (X := W)).left :=
    by have h := smul_snd_over (S := S) (G := G) (Z := W); exact congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) h
  have hmqW : (μ[G] ▷ W).left ≫ (snd G W).left =
      ((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left :=
    by have h := mul_snd_over (S := S) (G := G) (Z := W); exact congrArg (fun f : ((G ⊗ G) ⊗ W ⟶ W) => f.left) h
  have sq_ma := sq_m.paste_vert sq_a
  have sq_mq := sq_m.paste_vert sq_q
  have sq_ba := sq_b.paste_vert sq_a
  have sq_bq := sq_b.paste_vert sq_q
  have sq_ra := sq_r.paste_vert sq_a
  have sq_rq := sq_r.paste_vert sq_q
  have hLcHom : (equivariantConormalPullbackIso (G := G) i).hom =
      Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
    have h := equivariantConormalPullbackIso_hom_comp i sq_a sq_q
    calc (equivariantConormalPullbackIso (G := G) i).hom =
          (equivariantConormalPullbackIso (G := G) i).hom ≫
            (Stack.conormalCartesianMap sq_q ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv) := by
          exact (Category.comp_id _).symm.trans
            (congrArg ((equivariantConormalPullbackIso (G := G) i).hom ≫ ·)
              (Iso.hom_inv_id (asIso (Stack.conormalCartesianMap sq_q)))).symm
      _ = ((equivariantConormalPullbackIso (G := G) i).hom ≫
          Stack.conormalCartesianMap sq_q) ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv :=
        (Category.assoc _ _ _).symm
      _ = Stack.conormalCartesianMap sq_a ≫ (asIso (Stack.conormalCartesianMap sq_q)).inv := by
          rw [h]
  have hβma : (Scheme.Modules.pullbackCongr hmaZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_ba = Stack.conormalCartesianMap sq_ma :=
    conormalCartesianMap_congr sq_ma sq_ba hmaZ hmaW
  have hβbq : (Scheme.Modules.pullbackCongr hbqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_ra = Stack.conormalCartesianMap sq_bq :=
    conormalCartesianMap_congr sq_bq sq_ra hbqZ hbqW
  have hβmq : (Scheme.Modules.pullbackCongr hmqZ).hom.app (Scheme.Hom.conormal i.left).obj ≫
      Stack.conormalCartesianMap sq_rq = Stack.conormalCartesianMap sq_mq :=
    conormalCartesianMap_congr sq_mq sq_rq hmqZ hmqW
  haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left) := by
    rw [Over.comp_left]
    haveI : Flat (α_ G G W).hom.left := Flat.instOfIsOpenImmersion _
    haveI : Flat (snd G (G ⊗ W)).left := by
      change Flat (pullback.snd G.hom (G ⊗ W).hom)
      infer_instance
    infer_instance
  haveI : IsIso (Stack.conormalCartesianMap sq_rq) := by
    haveI : Flat (((α_ G G W).hom ≫ snd G (G ⊗ W)).left ≫ (snd G W).left) := by
      infer_instance
    exact Stack.relativeAmbientDifferenceFlatConormalIso sq_rq
  haveI : Mono (Stack.conormalCartesianMap sq_rq) :=
    IsIso.mono_of_iso _
  intro a q m b r hma hbq hmq
  with_reducible exact equivariantConormalPullbackIso_cocycle_aux i hmq hbq hma

end HodgeAtoms




