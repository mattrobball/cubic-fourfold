module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor_flat
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import Mathlib.Data.Fintype.Order

/-! # The functor of trivial torsors

An `S`-scheme `U` is sent to the trivial torsor `G × U` over `U`, as an object of the total
category of torsors; on total spaces an arrow `f` acts by `G × f`. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

variable {S : Scheme.{u}} (G : Grp (Over S))

/-- Arrows of the total category of torsors agree when their bases and their maps of total spaces
agree. -/
theorem torsorTotal_hom_ext {x y : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))}
    (φ ψ : x ⟶ y) (hb : φ.base = ψ.base)
    (h : ((torsorTotalSpace G).map φ).hom = ((torsorTotalSpace G).map ψ).hom) : φ = ψ := by
  rcases x with ⟨B₁, Q₁⟩
  rcases y with ⟨B₂, Q₂⟩
  rcases φ with ⟨fb, ff⟩
  rcases ψ with ⟨gb, gf⟩
  dsimp only at hb h
  subst hb
  let m₁ : Q₁ ⟶ QuotientStack.pullbackObj fb Q₂ := ff
  let m₂ : Q₁ ⟶ QuotientStack.pullbackObj fb Q₂ := gf
  have hu : m₁.u = m₂.u := by
    apply pullback.hom_ext
    · exact h
    · exact m₁.overT.trans m₂.overT.symm
  have hm : m₁ = m₂ := QuotientStackHom.ext hu
  change (⟨fb, m₁⟩ : (⟨B₁, Q₁⟩ : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) ⟶
    ⟨B₂, Q₂⟩) = ⟨fb, m₂⟩
  rw [hm]

variable [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The trivial-torsor object of `[pt/G]` over `U`: total space `G × U`, projection the
second projection, equivariant map to the point. -/
private def unitTrivialObj (U : Over S) : QuotientStackObj G.X (Over.mk (𝟙 S)) U where
  E := G.X ⊗ U
  π := snd G.X U
  act := TauCeti.freeModObj G.X U
  isTorsor := trivialTorsor_isFppfGTorsor_of_flat G.X U
  eps := Over.homMk ((snd G.X U).left ≫ U.hom)
    ((Category.comp_id _).trans (Over.w _))
  isEquivariant := by
    let _ : ModObj G.X (G.X ⊗ U) := TauCeti.freeModObj G.X U
    exact ⟨Over.mkIdTerminal.hom_ext _ _⟩

/-- The canonical map of trivial torsors induced by `f : U ⟶ V`. -/
private def unitPullbackHom (U V : Over S) (f : U ⟶ V) :
    unitTrivialObj G U ⟶ QuotientStack.pullbackObj f (unitTrivialObj G V) where
  u := (show (G.X ⊗ U) ⟶ pullback (snd G.X V) f from
    pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f)) (snd G.X U)
      (by simp))
  overT := pullback.lift_snd _ _ _
  isIso := by
    refine ⟨⟨(CartesianMonoidalCategory.lift
      (pullback.fst (snd G.X V) f ≫ fst G.X V) (pullback.snd (snd G.X V) f)), ?_, ?_⟩⟩
    · show pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
          (snd G.X U) (by simp) ≫
        CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
          (pullback.snd (snd G.X V) f) = 𝟙 (G.X ⊗ U)
      apply CartesianMonoidalCategory.hom_ext
      · calc (pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
              (snd G.X U) (by simp) ≫
            CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
              (pullback.snd (snd G.X V) f)) ≫ fst G.X U
            = pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
                (snd G.X U) (by simp) ≫
              (CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
                (pullback.snd (snd G.X V) f) ≫ fst G.X U) := Category.assoc _ _ _
          _ = pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
                (snd G.X U) (by simp) ≫
              (pullback.fst (snd G.X V) f ≫ fst G.X V) := by
            rw [CartesianMonoidalCategory.lift_fst]
          _ = (pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
                (snd G.X U) (by simp) ≫ pullback.fst (snd G.X V) f) ≫ fst G.X V :=
            (Category.assoc _ _ _).symm
          _ = CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f) ≫ fst G.X V := by
            rw [pullback.lift_fst]
          _ = fst G.X U := CartesianMonoidalCategory.lift_fst _ _
          _ = 𝟙 (G.X ⊗ U) ≫ fst G.X U := (Category.id_comp _).symm
      · calc (pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
              (snd G.X U) (by simp) ≫
            CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
              (pullback.snd (snd G.X V) f)) ≫ snd G.X U
            = pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
                (snd G.X U) (by simp) ≫
              (CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
                (pullback.snd (snd G.X V) f) ≫ snd G.X U) := Category.assoc _ _ _
          _ = pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
                (snd G.X U) (by simp) ≫ pullback.snd (snd G.X V) f := by
            simp only [CartesianMonoidalCategory.lift_snd]
          _ = snd G.X U := pullback.lift_snd _ _ _
          _ = 𝟙 (G.X ⊗ U) ≫ snd G.X U := (Category.id_comp _).symm
    · show CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
          (pullback.snd (snd G.X V) f) ≫
        pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
          (snd G.X U) (by simp) = 𝟙 (pullback (snd G.X V) f)
      apply pullback.hom_ext
      · calc (CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
              (pullback.snd (snd G.X V) f) ≫
            pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
              (snd G.X U) (by simp)) ≫ pullback.fst (snd G.X V) f
            = CartesianMonoidalCategory.lift (pullback.fst (snd G.X V) f ≫ fst G.X V)
                (pullback.snd (snd G.X V) f) ≫
              CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f) := by rw [Category.assoc, pullback.lift_fst]
          _ = 𝟙 (pullback (snd G.X V) f) ≫ pullback.fst (snd G.X V) f := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
                CartesianMonoidalCategory.lift_fst, Category.id_comp]
            · rw [Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
                CartesianMonoidalCategory.lift_snd, Category.id_comp, pullback.condition]
      · rw [Category.assoc, pullback.lift_snd, CartesianMonoidalCategory.lift_snd,
          Category.id_comp]
  equivariant := by
    let _ : ModObj G.X (G.X ⊗ U) := TauCeti.freeModObj G.X U
    let _ : ModObj G.X (G.X ⊗ V) := TauCeti.freeModObj G.X V
    have hαfst : ∀ {P : Over S}, (α_ G.X G.X P).inv ≫ fst (G.X ⊗ G.X) P =
        CartesianMonoidalCategory.lift (fst G.X (G.X ⊗ P))
          (snd G.X (G.X ⊗ P) ≫ fst G.X P) := by
      intro P
      ext <;> simp
    have hγfstU : γ[G.X, G.X ⊗ U] ≫ fst G.X U =
        CartesianMonoidalCategory.lift (fst G.X (G.X ⊗ U))
          (snd G.X (G.X ⊗ U) ≫ fst G.X U) ≫ μ[G.X] := by
      rw [TauCeti.freeMod_smul, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc, hαfst]
    have hγfstV : γ[G.X, G.X ⊗ V] ≫ fst G.X V =
        CartesianMonoidalCategory.lift (fst G.X (G.X ⊗ V))
          (snd G.X (G.X ⊗ V) ≫ fst G.X V) ≫ μ[G.X] := by
      rw [TauCeti.freeMod_smul, Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
        ← Category.assoc, hαfst]
    have hγsndU : γ[G.X, G.X ⊗ U] ≫ snd G.X U =
        snd G.X (G.X ⊗ U) ≫ snd G.X U := by
      rw [TauCeti.freeMod_smul, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.associator_inv_snd]
    have hγsndV : γ[G.X, G.X ⊗ V] ≫ snd G.X V =
        snd G.X (G.X ⊗ V) ≫ snd G.X V := by
      rw [TauCeti.freeMod_smul, Category.assoc, CartesianMonoidalCategory.whiskerRight_snd,
        CartesianMonoidalCategory.associator_inv_snd]
    have hSMulFst : pullbackSMul (snd G.X V) f hγsndV ≫ pullback.fst (snd G.X V) f =
        (G.X ◁ pullback.fst (snd G.X V) f) ≫ γ[G.X, G.X ⊗ V] := pullback.lift_fst _ _ _
    have hSMulSnd : pullbackSMul (snd G.X V) f hγsndV ≫ pullback.snd (snd G.X V) f =
        snd G.X (pullback (snd G.X V) f) ≫ pullback.snd (snd G.X V) f :=
      pullback.lift_snd _ _ _
    refine { smul_hom := ?_ }
    change γ[G.X, G.X ⊗ U] ≫
        pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
          (snd G.X U) (by simp) =
      (G.X ◁ pullback.lift (CartesianMonoidalCategory.lift (fst G.X U) (snd G.X U ≫ f))
        (snd G.X U) (by simp)) ≫
        pullbackSMul (snd G.X V) f hγsndV
    apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
        rw [hγfstU, reassoc_of% hSMulFst, hγfstV, ← MonoidalCategory.whiskerLeft_comp_assoc,
          pullback.lift_fst]
        simp only [CartesianMonoidalCategory.comp_lift_assoc,
          CartesianMonoidalCategory.whiskerLeft_fst, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          CartesianMonoidalCategory.lift_fst]
      · simp only [Category.assoc, pullback.lift_fst_assoc, CartesianMonoidalCategory.lift_snd]
        rw [← Category.assoc γ[G.X, G.X ⊗ U], hγsndU, reassoc_of% hSMulFst, hγsndV,
          ← MonoidalCategory.whiskerLeft_comp_assoc, pullback.lift_fst]
        simp only [Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc,
          CartesianMonoidalCategory.lift_snd]
    · rw [Category.assoc, pullback.lift_snd, hγsndU, Category.assoc, hSMulSnd, ← Category.assoc,
        CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc, pullback.lift_snd]
  commutes := Over.mkIdTerminal.hom_ext _ _


private def unitArrow {U V : Over S} (f : U ⟶ V) :
    (⟨U, unitTrivialObj G U⟩ : Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S)))) ⟶
      ⟨V, unitTrivialObj G V⟩ :=
  ⟨f, unitPullbackHom G U V f⟩

omit [IsAffineHom G.X.hom] in
private lemma torsorTotalSpace_unitArrow {U V : Over S} (f : U ⟶ V) :
    ((torsorTotalSpace G).map (unitArrow G f)).hom = (G.X ◁ f : G.X ⊗ U ⟶ G.X ⊗ V) := by
  have h : ((torsorTotalSpace G).map (unitArrow G f)).hom =
      (unitPullbackHom G U V f).u ≫ pullback.fst (snd G.X V) f := rfl
  refine h.trans ((pullback.lift_fst _ _ _).trans ?_)
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · simp

/-- The functor sending an `S`-scheme `U` to the trivial torsor `G × U` over `U`. -/
@[blueprint "trivial_torsor_functor"]
def trivialTorsorFunctor :
    Over S ⥤ Pseudofunctor.CoGrothendieck (quotientSlice G.X (Over.mk (𝟙 S))) where
  obj U := ⟨U, unitTrivialObj G U⟩
  map f := unitArrow G f
  map_id U := by
    apply torsorTotal_hom_ext
    · rfl
    · rw [torsorTotalSpace_unitArrow, (torsorTotalSpace G).map_id]
      exact MonoidalCategory.whiskerLeft_id _ _
  map_comp f g := by
    apply torsorTotal_hom_ext
    · rfl
    · rw [torsorTotalSpace_unitArrow, (torsorTotalSpace G).map_comp, Mod.comp_hom',
        torsorTotalSpace_unitArrow, torsorTotalSpace_unitArrow]
      exact MonoidalCategory.whiskerLeft_comp _ _ _

omit [IsAffineHom G.X.hom] in
/-- The trivial torsor functor lies over the base. -/
theorem trivialTorsorFunctor_forget :
    trivialTorsorFunctor G ⋙ Pseudofunctor.CoGrothendieck.forget _ = 𝟭 (Over S) := by rfl

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem unit_whisker {U V : Over S} (f : U ⟶ V) :
    lift (toUnit U ≫ η[G.X]) (𝟙 U) ≫ G.X ◁ f = f ≫ lift (toUnit V ≫ η[G.X]) (𝟙 V) := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerLeft_fst, lift_fst, Category.assoc, lift_fst, ← Category.assoc,
      toUnit_unique (f ≫ toUnit V) (toUnit U)]
  · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp, Category.assoc,
      lift_snd, Category.comp_id]

/-- The unit sections of the trivial torsors, as a marked family. -/
@[blueprint "trivial_torsor_pointed_family"]
def trivialTorsorPointedFamily : PointedTorsorFamily (trivialTorsorFunctor G) where
  sec U := lift (toUnit U ≫ η[G.X]) (𝟙 U)
  sec_π _ := lift_snd _ _
  sec_map f := (congrArg (_ ≫ ·) (torsorTotalSpace_unitArrow G f)).trans (unit_whisker G f)

end HodgeAtoms.Stack
