module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.defs
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.grothendieck_eqbase_iso
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_groupoid
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_evaluation_translation
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.hom
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory in
/-- Trivialization of a pointed fppf `G`-torsor: a section `s : U ⟶ q.E` induces an isomorphism
`G.X ⊗ U ≅ q.E` in `Over S` via `(g, u) ↦ g • s(u)`. -/
private noncomputable def pointedTorsorTrivialization {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) :
    G.X ⊗ U ≅ q.E := by
  letI := q.act
  letI := q.isTorsor
  let actOver := IsFppfGTorsor.actOver (G := G.X) (π := q.π)
  let shear := fppfTorsorMap q.π actOver
  haveI : IsIso shear := IsFppfGTorsor.isTorsorIso
  let hom : G.X ⊗ U ⟶ q.E := (𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E]
  let diag : q.E.left ⟶ pullback q.π.left q.π.left :=
    pullback.lift (𝟙 q.E.left) (q.π.left ≫ s.left) (by
      rw [Category.id_comp, Category.assoc, ← Over.comp_left, hs, Over.id_left, Category.comp_id])
  have hshearW : inv shear ≫ (G.X ⊗ q.E).hom = pullback.fst q.π.left q.π.left ≫ q.E.hom := by
    rw [IsIso.inv_comp_eq, eq_comm]
    change shear ≫ pullback.fst q.π.left q.π.left ≫ q.E.hom = (G.X ⊗ q.E).hom
    rw [← Category.assoc, show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_fst]
    exact Over.w γ[G.X, q.E]
  have hdiagInvW : (diag ≫ inv shear) ≫ (G.X ⊗ q.E).hom = q.E.hom := by
    rw [Category.assoc, hshearW, ← Category.assoc, pullback.lift_fst, Category.id_comp]
  let liftGE : q.E ⟶ G.X ⊗ q.E := Over.homMk (diag ≫ inv shear) hdiagInvW
  let invHom : q.E ⟶ G.X ⊗ U := liftGE ≫ (𝟙 G.X ⊗ₘ q.π)
  refine { hom := hom, inv := invHom, hom_inv_id := ?_, inv_hom_id := ?_ }
  · apply Over.OverMorphism.ext
    change hom.left ≫ (diag ≫ inv shear) ≫ (𝟙 G.X ⊗ₘ q.π).left = 𝟙 (G.X ⊗ U).left
    have hhom_diag : hom.left ≫ diag = (𝟙 G.X ⊗ₘ s).left ≫ shear := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.comp_id, Category.assoc,
          show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_fst, ← Over.comp_left]
      · have hsnd : (snd G.X U ≫ s) ≫ q.π = snd G.X U := by rw [Category.assoc, hs, Category.comp_id]
        rw [Category.assoc, pullback.lift_snd, ← Category.assoc, ← Over.comp_left,
          Category.assoc, actOver, ← Category.assoc, tensorHom_snd,
          Over.comp_left, Category.assoc, show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap]
        rw [Category.assoc, pullback.lift_snd]
        simp only [← Over.comp_left]
        rw [tensorHom_snd]
        congr 1
        rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, hhom_diag]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Over.comp_left, MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, hs,
      MonoidalCategory.id_tensorHom_id, Over.id_left]
  · have h_snd : liftGE ≫ snd G.X q.E = q.π ≫ s := by
      apply Over.OverMorphism.ext
      change diag ≫ inv shear ≫ (snd G.X q.E).left = (q.π ≫ s).left
      have hs2 : shear ≫ pullback.snd q.π.left q.π.left = (snd G.X q.E).left := by
        rw [show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_snd]
      rw [← hs2, IsIso.inv_hom_id_assoc, pullback.lift_snd, Over.comp_left]
    have h_idem : liftGE ≫ (𝟙 G.X ⊗ₘ (q.π ≫ s)) = liftGE := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, Category.comp_id]
      · rw [Category.assoc, tensorHom_snd, ← Category.assoc, h_snd,
          Category.assoc, ← Category.assoc s, hs, Category.id_comp]
    change (liftGE ≫ (𝟙 G.X ⊗ₘ q.π)) ≫ (𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E] = 𝟙 q.E
    rw [Category.assoc, ← Category.assoc (𝟙 G.X ⊗ₘ q.π), MonoidalCategory.tensorHom_comp_tensorHom,
      Category.id_comp, ← Category.assoc, h_idem]
    apply Over.OverMorphism.ext
    change (diag ≫ inv shear) ≫ γ[G.X, q.E].left = 𝟙 q.E.left
    have hs1 : shear ≫ pullback.fst q.π.left q.π.left = γ[G.X, q.E].left := by
      rw [show shear = fppfTorsorMap q.π actOver from rfl, fppfTorsorMap, pullback.lift_fst]
    rw [Category.assoc, ← hs1, IsIso.inv_hom_id_assoc, pullback.lift_fst]


open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory in
/-- Any two pointed fppf `G`-torsors over `U` are isomorphic in `[Spec S / G](U)` via a
`G`-equivariant isomorphism over `U`. -/
private noncomputable def pointedTorsorIso {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    (s₂ : U ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 U) :
    QuotientStackHom q₁ q₂ := by
  letI := q₁.act
  letI := q₂.act
  letI := q₁.isTorsor
  letI := q₂.isTorsor
  let e₁ := pointedTorsorTrivialization G q₁ s₁ hs₁
  let e₂ := pointedTorsorTrivialization G q₂ s₂ hs₂
  let u : q₁.E ⟶ q₂.E := e₁.inv ≫ e₂.hom
  have he₁_over : e₁.hom ≫ q₁.π = snd G.X U := by
    change ((𝟙 G.X ⊗ₘ s₁) ≫ γ[G.X, q₁.E]) ≫ q₁.π = snd G.X U
    rw [Category.assoc, IsFppfGTorsor.actOver, ← Category.assoc, tensorHom_snd,
      Category.assoc, hs₁, Category.comp_id]
  have he₂_over : e₂.hom ≫ q₂.π = snd G.X U := by
    change ((𝟙 G.X ⊗ₘ s₂) ≫ γ[G.X, q₂.E]) ≫ q₂.π = snd G.X U
    rw [Category.assoc, IsFppfGTorsor.actOver, ← Category.assoc, tensorHom_snd,
      Category.assoc, hs₂, Category.comp_id]
  have hu_over : u ≫ q₂.π = q₁.π := by
    change (e₁.inv ≫ e₂.hom) ≫ q₂.π = q₁.π
    rw [Category.assoc, he₂_over, ← he₁_over, Iso.inv_hom_id_assoc]
  have he_equiv : ∀ (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U) (s : U ⟶ q.E)
      (hs : s ≫ q.π = 𝟙 U),
      letI := q.act
      (μ[G.X] ⊗ₘ 𝟙 U) ≫ (pointedTorsorTrivialization G q s hs).hom =
        (α_ G.X G.X U).hom ≫ (𝟙 G.X ⊗ₘ (pointedTorsorTrivialization G q s hs).hom) ≫ γ[G.X, q.E] := by
    intro q s hs
    letI := q.act
    change (μ[G.X] ⊗ₘ 𝟙 U) ≫ (𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E] =
      (α_ G.X G.X U).hom ≫ (𝟙 G.X ⊗ₘ ((𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E])) ≫ γ[G.X, q.E]
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
    have h1 : (μ[G.X] ⊗ₘ s) = (𝟙 (G.X ⊗ G.X) ⊗ₘ s) ≫ (μ[G.X] ⊗ₘ 𝟙 q.E) := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    have hmul : (μ[G.X] ⊗ₘ 𝟙 q.E) ≫ γ[G.X, q.E] = (α_ G.X G.X q.E).hom ≫ (𝟙 G.X ⊗ₘ γ[G.X, q.E]) ≫ γ[G.X, q.E] := by
      simpa [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using ModObj.mul_smul (M := G.X) q.E
    rw [h1, Category.assoc, hmul]
    have hassoc : (𝟙 (G.X ⊗ G.X) ⊗ₘ s) ≫ (α_ G.X G.X q.E).hom = (α_ G.X G.X U).hom ≫ (𝟙 G.X ⊗ₘ (𝟙 G.X ⊗ₘ s)) := by
      rw [← MonoidalCategory.id_tensorHom_id G.X G.X]; exact MonoidalCategory.associator_naturality _ _ _
    rw [reassoc_of% hassoc, ← Category.assoc (𝟙 G.X ⊗ₘ (𝟙 G.X ⊗ₘ s)), MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have hu_equiv : IsModHom G.X u := by
    refine ⟨?_⟩
    have h1 := he_equiv q₁ s₁ hs₁
    have h2 := he_equiv q₂ s₂ hs₂
    calc γ[G.X, q₁.E] ≫ (e₁.inv ≫ e₂.hom)
        = (𝟙 G.X ⊗ₘ e₁.inv) ≫ (𝟙 G.X ⊗ₘ e₁.hom) ≫ γ[G.X, q₁.E] ≫ e₁.inv ≫ e₂.hom := by
            rw [← Category.assoc (𝟙 G.X ⊗ₘ e₁.inv), MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp,
              Iso.inv_hom_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
      _ = (𝟙 G.X ⊗ₘ e₁.inv) ≫ (α_ G.X G.X U).inv ≫ (μ[G.X] ⊗ₘ 𝟙 U) ≫ e₂.hom := by
            have h1' : (𝟙 G.X ⊗ₘ e₁.hom) ≫ γ[G.X, q₁.E] =
                (α_ G.X G.X U).inv ≫ (μ[G.X] ⊗ₘ 𝟙 U) ≫ e₁.hom := by
              rw [h1, Iso.inv_hom_id_assoc]
            rw [← Category.assoc (𝟙 G.X ⊗ₘ e₁.hom), h1']
            simp only [Category.assoc, Iso.hom_inv_id_assoc]
      _ = (𝟙 G.X ⊗ₘ (e₁.inv ≫ e₂.hom)) ≫ γ[G.X, q₂.E] := by
            rw [h2, Iso.inv_hom_id_assoc, MonoidalCategory.tensorHom_comp_tensorHom_assoc, Category.id_comp]
  exact
    { u := u
      overT := hu_over
      isIso := inferInstance
      equivariant := hu_equiv
      commutes := Limits.IsTerminal.hom_ext Over.mkIdTerminal _ _ }

open CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory in
/-- The isomorphism `pointedTorsorIso` sends `s₁` to `s₂`. -/
private lemma pointedTorsorIso_section {S : Scheme.{u}} (G : Grp (Over S))
    {U : Over S} (q₁ q₂ : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s₁ : U ⟶ q₁.E) (hs₁ : s₁ ≫ q₁.π = 𝟙 U)
    (s₂ : U ⟶ q₂.E) (hs₂ : s₂ ≫ q₂.π = 𝟙 U) :
    s₁ ≫ (pointedTorsorIso G q₁ q₂ s₁ hs₁ s₂ hs₂).u = s₂ := by
  let ιU : U ⟶ G.X ⊗ U := lift (toUnit U ≫ η[G.X]) (𝟙 U)
  have hsec : ∀ (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U) (s : U ⟶ q.E)
      (hs : s ≫ q.π = 𝟙 U),
      ιU ≫ (pointedTorsorTrivialization G q s hs).hom = s := by
    intro q s hs
    letI := q.act
    change lift (toUnit U ≫ η[G.X]) (𝟙 U) ≫ (𝟙 G.X ⊗ₘ s) ≫ γ[G.X, q.E] = s
    rw [← Category.assoc, CartesianMonoidalCategory.lift_map, Category.comp_id, Category.id_comp]
    have h1 : lift (toUnit U ≫ η[G.X]) s =
        s ≫ (λ_ q.E).inv ≫ (η[G.X] ⊗ₘ 𝟙 q.E) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp only [lift_fst, Category.assoc, tensorHom_fst]
        rw [← Category.assoc (λ_ q.E).inv, leftUnitor_inv_fst, ← Category.assoc,
          toUnit_unique (s ≫ toUnit q.E) (toUnit U)]
      · rw [lift_snd, Category.assoc, Category.assoc, tensorHom_snd, Category.comp_id,
          leftUnitor_inv_snd, Category.comp_id]
    have hone : (η[G.X] ⊗ₘ 𝟙 q.E) ≫ γ[G.X, q.E] = (λ_ q.E).hom := by
      simpa [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom] using ModObj.one_smul (M := G.X) q.E
    rw [h1, Category.assoc, Category.assoc, hone, Iso.inv_hom_id, Category.comp_id]
  calc s₁ ≫ (pointedTorsorIso G q₁ q₂ s₁ hs₁ s₂ hs₂).u
      = (ιU ≫ (pointedTorsorTrivialization G q₁ s₁ hs₁).hom) ≫
        (pointedTorsorTrivialization G q₁ s₁ hs₁).inv ≫
        (pointedTorsorTrivialization G q₂ s₂ hs₂).hom := by
          change s₁ ≫ (pointedTorsorTrivialization G q₁ s₁ hs₁).inv ≫
            (pointedTorsorTrivialization G q₂ s₂ hs₂).hom = _
          rw [hsec q₁ s₁ hs₁]
    _ = ιU ≫ (pointedTorsorTrivialization G q₂ s₂ hs₂).hom := by
        rw [Category.assoc, Iso.hom_inv_id_assoc]
    _ = s₂ := hsec q₂ s₂ hs₂

/-- Every fibre of a coherent group action on a groupoid-fibred slice stack is a groupoid. -/
lemma isGroupoid_coherentAction_obj {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (a : Grothendieck (deloopedPresheaf (yonedaGrp.obj G))) :
    IsGroupoid (A.action.obj ⟨a⟩) := by
  let U : (Over S)ᵒᵖ := a.base
  have ha : a = (yonedaGrp.obj G).singleObjSection.toFunctor.obj U := by
    cases a with
    | mk base fiber =>
      cases fiber with
      | unit => rfl
  rw [ha]
  have hEq : A.action.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj U⟩ = F.obj ⟨U⟩ :=
    congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨U⟩) A.restrict
  rw [hEq]
  exact hFG U

/-- Construct an isomorphism in `Pseudofunctor.CoGrothendieck` from a base isomorphism and a fibre isomorphism. -/
private noncomputable def coGrothendieck_isoMk {C : Type*} [Category C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat} {x y : Pseudofunctor.CoGrothendieck F}
    (eB : x.base ≅ y.base)
    (eF : x.fiber ≅ (F.map eB.hom.op.toLoc).toFunctor.obj y.fiber) : x ≅ y :=
  let m : x ⟶ y := ⟨eB.hom, eF.hom⟩
  haveI : IsIso m :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
      m inferInstance inferInstance
  asIso m

/-- Construct a morphism in `Pseudofunctor.Grothendieck` over `eqToHom hb`. -/
private noncomputable def grothendieck_homOfEqBase {C : Type*} [Category C]
    {F : LocallyDiscrete C ⥤ᵖ Cat} {x y : Pseudofunctor.Grothendieck F}
    (hb : x.base = y.base)
    (hf : (eqToHom (congrArg (fun a => F.obj ⟨a⟩) hb)).toFunctor.obj x.fiber ⟶ y.fiber) :
    x ⟶ y := by
  rcases x with ⟨bx, fx⟩
  rcases y with ⟨by_, fy⟩
  dsimp at hb hf
  subst hb
  exact ⟨𝟙 bx, (F.mapId ⟨bx⟩).hom.toNatTrans.app fx ≫ hf⟩

private lemma grothendieck_homOfEqBase_base {C : Type*} [Category C]
    {F : LocallyDiscrete C ⥤ᵖ Cat} {x y : Pseudofunctor.Grothendieck F}
    (hb : x.base = y.base)
    (hf : (eqToHom (congrArg (fun a => F.obj ⟨a⟩) hb)).toFunctor.obj x.fiber ⟶ y.fiber) :
    (grothendieck_homOfEqBase hb hf).base = eqToHom hb := by
  rcases x with ⟨bx, fx⟩
  rcases y with ⟨by_, fy⟩
  dsimp at hb hf
  subst hb
  rfl

/-- Unique factorization of a morphism in `Pseudofunctor.Grothendieck` over `eqToHom hby`
when the target fibre is a groupoid. -/
private lemma grothendieck_unique_hom_of_eqBase {C : Type*} [Category C]
    {F : LocallyDiscrete C ⥤ᵖ Cat}
    (hFG : ∀ a : C, IsGroupoid (F.obj ⟨a⟩))
    {x₁ x₂ y₁ y₂ : Pseudofunctor.Grothendieck F}
    (e₀ : x₁ ⟶ x₂) (m₁ : x₁ ⟶ y₁) (m₂ : x₂ ⟶ y₂)
    (hby : y₁.base = y₂.base)
    (hbaseEq : m₁.base ≫ eqToHom hby = e₀.base ≫ m₂.base) :
    ∃! (α : y₁ ⟶ y₂), α.base = eqToHom hby ∧ m₁ ≫ α = e₀ ≫ m₂ := by
  rcases y₁ with ⟨by1, fy1⟩
  rcases y₂ with ⟨by2, fy2⟩
  dsimp at hby hbaseEq
  subst hby
  simp only [eqToHom_refl, Category.comp_id] at hbaseEq ⊢
  haveI : IsGroupoid (F.obj ⟨by1⟩) := hFG by1
  haveI : IsIso m₁.fiber := IsGroupoid.all_isIso m₁.fiber
  let e_base : (F.map m₁.base.toLoc).toFunctor.obj x₁.fiber =
      (F.map (e₀ ≫ m₂).base.toLoc).toFunctor.obj x₁.fiber :=
    congrArg (fun g => (F.map g.toLoc).toFunctor.obj x₁.fiber) hbaseEq
  let fib' : fy1 ⟶ fy2 := inv m₁.fiber ≫ eqToHom e_base ≫ (e₀ ≫ m₂).fiber
  let α : (⟨by1, fy1⟩ : Pseudofunctor.Grothendieck F) ⟶ ⟨by1, fy2⟩ :=
    ⟨𝟙 by1, (F.mapId ⟨by1⟩).hom.toNatTrans.app fy1 ≫ fib'⟩
  have hnat_m1 : (F.map (𝟙 by1).toLoc).toFunctor.map m₁.fiber ≫ (F.mapId ⟨by1⟩).hom.toNatTrans.app fy1 =
      (F.mapId ⟨by1⟩).hom.toNatTrans.app ((F.map m₁.base.toLoc).toFunctor.obj x₁.fiber) ≫ m₁.fiber :=
    (F.mapId ⟨by1⟩).hom.toNatTrans.naturality m₁.fiber
  have hα_eq : m₁ ≫ α = e₀ ≫ m₂ := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (by simp [α, hbaseEq]) ?_
    simp only [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber, α, fib']
    erw [← Category.assoc ((F.map (𝟙 by1).toLoc).toFunctor.map m₁.fiber), hnat_m1]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    simp [F.mapComp_id_right_hom_app, Bicategory.Strict.rightUnitor_eqToIso,
      PrelaxFunctor.map₂_eqToHom, ← reassoc_of% Cat.Hom₂.comp_app, e_base]
    erw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  refine ⟨α, ⟨rfl, hα_eq⟩, fun β ⟨hβb, hβeq⟩ => ?_⟩
  exact (grothendieck_cancel_left m₁ (hβb.symm) (hα_eq.trans hβeq.symm)).symm

private noncomputable def isoTransportEq {C₁ C₂ D : Cat.{u, u + 1}} (h₁ : C₁ = D) (h₂ : C₂ = D)
    {x : C₁} {y : C₂} (e : (eqToHom h₁).toFunctor.obj x ≅ (eqToHom h₂).toFunctor.obj y) :
    (eqToHom (h₁.trans h₂.symm)).toFunctor.obj x ≅ y := by
  subst h₁; subst h₂; exact e

/-- Two coherent equivariant maps from a pointed fppf `G`-torsor whose evaluations at the section
are isomorphic are isomorphic in `CoherentEquivariantMaps G A Q`. -/
private lemma coherentEquivariantMaps_iso_of_eval_iso {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (Q : Mod (Over S) G.X) {U : Over S} (π : Q.X ⟶ U) [IsFppfGTorsor (G := G.X) π]
    (s : U ⟶ Q.X) (hs : s ≫ π = 𝟙 U)
    (V₁ V₂ : CoherentEquivariantMaps G A Q)
    (e : coherentEquivariantMap_at G A Q U s V₁ ≅ coherentEquivariantMap_at G A Q U s V₂) :
    Nonempty (V₁ ≅ V₂) := by
  let b := Grothendieck.forget (schemeActionPoints G Q.X ⋙ discreteCat.{u, u})
  let o : SchemeActionLabels G Q :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
  let h₀ : Limits.IsInitial o := torsorSectionIsInitialLabelledPoint G Q π s hs
  have hAG : ∀ a, IsGroupoid (A.action.obj ⟨a⟩) := fun a => isGroupoid_coherentAction_obj G hFG A a
  have hbase : ∀ (V : CoherentEquivariantMaps G A Q) (y : SchemeActionLabels G Q),
      (V.val.obj y).base = b.obj y := fun V y => CategoryTheory.Functor.congr_obj V.property y
  have hbo : (V₁.val.obj o).base = (V₂.val.obj o).base :=
    (hbase V₁ o).trans (hbase V₂ o).symm
  have heval_fib : (eqToHom (congrArg (fun a => A.action.obj ⟨a⟩) hbo)).toFunctor.obj
      (V₁.val.obj o).fiber ≅ (V₂.val.obj o).fiber := by
    have h1 := congrArg (fun a => A.action.obj ⟨a⟩) (hbase V₁ o)
    have h2 := congrArg (fun a => A.action.obj ⟨a⟩) (hbase V₂ o)
    have h3 : A.action.obj ⟨b.obj o⟩ = F.obj ⟨op U⟩ :=
      congrArg (fun (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) => K.obj ⟨op U⟩) A.restrict
    exact isoTransportEq (h1.trans h3) (h2.trans h3) e
  let eoHom : V₁.val.obj o ⟶ V₂.val.obj o := grothendieck_homOfEqBase hbo heval_fib.hom
  have hUnique : ∀ (y : SchemeActionLabels G Q),
      ∃! (α : V₁.val.obj y ⟶ V₂.val.obj y),
        α.base = eqToHom ((hbase V₁ y).trans (hbase V₂ y).symm) ∧
        V₁.val.map (h₀.to y) ≫ α = eoHom ≫ V₂.val.map (h₀.to y) := by
    intro y
    let m₁ := V₁.val.map (h₀.to y)
    let m₂ := V₂.val.map (h₀.to y)
    have hby : (V₁.val.obj y).base = (V₂.val.obj y).base := (hbase V₁ y).trans (hbase V₂ y).symm
    have hbaseEq : m₁.base ≫ eqToHom hby = eoHom.base ≫ m₂.base := by
      have hm1 : m₁.base = eqToHom (hbase V₁ o) ≫ b.map (h₀.to y) ≫ eqToHom (hbase V₁ y).symm :=
        Functor.congr_hom V₁.property (h₀.to y)
      have hm2 : m₂.base = eqToHom (hbase V₂ o) ≫ b.map (h₀.to y) ≫ eqToHom (hbase V₂ y).symm :=
        Functor.congr_hom V₂.property (h₀.to y)
      rw [hm1, hm2, grothendieck_homOfEqBase_base]
      simp [hbo, hby, Category.assoc]
    exact grothendieck_unique_hom_of_eqBase hAG eoHom m₁ m₂ hby hbaseEq
  let αApp : ∀ y, V₁.val.obj y ⟶ V₂.val.obj y := fun y => (hUnique y).choose
  have hαSpec : ∀ y, (αApp y).base = eqToHom ((hbase V₁ y).trans (hbase V₂ y).symm) ∧
      V₁.val.map (h₀.to y) ≫ αApp y = eoHom ≫ V₂.val.map (h₀.to y) :=
    fun y => (hUnique y).choose_spec.1
  let αNat : V₁.val ⟶ V₂.val :=
    { app := αApp
      naturality := fun {y y'} f => by
        have hf : h₀.to y ≫ f = h₀.to y' := h₀.hom_ext _ _
        have hL : V₁.val.map (h₀.to y) ≫ (V₁.val.map f ≫ αApp y') =
            eoHom ≫ V₂.val.map (h₀.to y') := by
          rw [← Category.assoc, ← V₁.val.map_comp, hf, (hαSpec y').2]
        have hR : V₁.val.map (h₀.to y) ≫ (αApp y ≫ V₂.val.map f) =
            eoHom ≫ V₂.val.map (h₀.to y') := by
          rw [← Category.assoc, (hαSpec y).2, Category.assoc, ← V₂.val.map_comp, hf]
        haveI : IsGroupoid (A.action.obj ⟨(V₁.val.obj y).base⟩) := hAG _
        have : IsIso (V₁.val.map (h₀.to y)).fiber := IsGroupoid.all_isIso _
        have hbase_eq : (V₁.val.map f ≫ αApp y').base = (αApp y ≫ V₂.val.map f).base := by
          have hm1 : (V₁.val.map f).base = eqToHom (hbase V₁ y) ≫ b.map f ≫ eqToHom (hbase V₁ y').symm :=
            Functor.congr_hom V₁.property f
          have hm2 : (V₂.val.map f).base = eqToHom (hbase V₂ y) ≫ b.map f ≫ eqToHom (hbase V₂ y').symm :=
            Functor.congr_hom V₂.property f
          simp [Pseudofunctor.Grothendieck.categoryStruct_comp_base, hm1, hm2,
            (hαSpec y).1, (hαSpec y').1, Category.assoc]
        exact grothendieck_cancel_left (V₁.val.map (h₀.to y)) hbase_eq (hL.trans hR.symm) }
  haveI : ∀ y, IsIso (αNat.app y) := fun y => by
    have hby : (V₁.val.obj y).base = (V₂.val.obj y).base := (hbase V₁ y).trans (hbase V₂ y).symm
    haveI : IsGroupoid (A.action.obj ⟨(V₂.val.obj y).base⟩) := hAG _
    have : IsIso (αNat.app y).fiber := IsGroupoid.all_isIso _
    exact grothendieck_isIso_of_eqBase hby (αNat.app y) (hαSpec y).1
  haveI : IsIso αNat := NatIso.isIso_of_isIso_app αNat
  let φ : V₁ ⟶ V₂ := ⟨αNat, IsHomLift.of_commsq _ _ _ V₁.property V₂.property (by
    ext y
    change (αNat.app y).base ≫ (eqToHom V₂.property).app y = (eqToHom V₁.property).app y ≫ 𝟙 _
    simp [eqToHom_app, αNat, (hαSpec y).1]
    exact eqToHom_trans _ _)⟩
  let ψ : V₂ ⟶ V₁ := ⟨inv αNat, IsHomLift.of_commsq _ _ _ V₂.property V₁.property (by
    ext y
    change ((inv αNat).app y).base ≫ (eqToHom V₁.property).app y = (eqToHom V₂.property).app y ≫ 𝟙 _
    have h1 := congrArg (fun (τ : V₁.val ⟶ V₁.val) => (τ.app y).base) (IsIso.hom_inv_id αNat)
    simp only [NatTrans.comp_app, NatTrans.id_app, Pseudofunctor.Grothendieck.categoryStruct_comp_base,
      Pseudofunctor.Grothendieck.categoryStruct_id_base, αNat, (hαSpec y).1] at h1
    have h2 : ((inv αNat).app y).base = eqToHom ((hbase V₂ y).trans (hbase V₁ y).symm) := by
      have := congrArg (eqToHom ((hbase V₂ y).trans (hbase V₁ y).symm) ≫ ·) h1
      simpa [Category.assoc] using this
    rw [h2]
    simp [eqToHom_app]
    exact eqToHom_trans _ _)⟩
  exact ⟨{
    hom := φ
    inv := ψ
    hom_inv_id := Subtype.ext (IsIso.hom_inv_id αNat)
    inv_hom_id := Subtype.ext (IsIso.inv_hom_id αNat) }⟩

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
/-- `hIsoTot` for arbitrary bases `V₁`, `V₂`, equal to `U` by `hU₁`, `hU₂`. -/
lemma equivariantRankLocus_rankPred_act_isoTot {B : Scheme.{u}}
    {G : {G : Grp (Over B) // IsSplitTorusOver G}}
    [IsAffineHom G.val.X.hom] [Flat G.val.X.hom] [LocallyOfFinitePresentation G.val.X.hom]
    (F : EquivariantDMStack B G)
    (U : Over B)
    (gx : F.stack.val.obj ⟨op U⟩)
    (V₁ V₂ : Over B)
    (f₁ : (quotientSlice G.val.X (Over.mk (𝟙 B))).obj ⟨op V₁⟩)
    (f₂ : (quotientSlice G.val.X (Over.mk (𝟙 B))).obj ⟨op V₂⟩)
    (o₁ : CoherentEquivariantMaps G.val F.action
      ((torsorTotalSpace G.val).obj (⟨V₁, f₁⟩ : Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B))))))
    (o₂ : CoherentEquivariantMaps G.val F.action
      ((torsorTotalSpace G.val).obj (⟨V₂, f₂⟩ : Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B))))))
    (hU₁ : V₁ = U) (hU₂ : V₂ = U)
    (s₁g : V₁ ⟶ f₁.E) (hs₁g : s₁g ≫ f₁.π = 𝟙 V₁)
    (s₂ : V₂ ⟶ f₂.E) (hs₂ : s₂ ≫ f₂.π = 𝟙 V₂)
    (he₁g : (eqToHom (congrArg (fun V => F.stack.val.obj ⟨op V⟩) hU₁)).toFunctor.obj
      (coherentEquivariantMap_at G.val F.action
        ((torsorTotalSpace G.val).obj (⟨V₁, f₁⟩ : Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B))))) V₁ s₁g o₁) ≅ gx)
    (he₂ : (eqToHom (congrArg (fun V => F.stack.val.obj ⟨op V⟩) hU₂)).toFunctor.obj
      (coherentEquivariantMap_at G.val F.action
        ((torsorTotalSpace G.val).obj (⟨V₂, f₂⟩ : Pseudofunctor.CoGrothendieck (quotientSlice G.val.X (Over.mk (𝟙 B))))) V₂ s₂ o₂) ≅ gx) :
    Nonempty (((⟨⟨V₁, f₁⟩, o₁⟩ : StackActionQuotientTotal G.val F.action)) ≅ ((⟨⟨V₂, f₂⟩, o₂⟩ : StackActionQuotientTotal G.val F.action))) := by
  let y₁ : StackActionQuotientTotal G.val F.action := ⟨⟨V₁, f₁⟩, o₁⟩
  let y₂ : StackActionQuotientTotal G.val F.action := ⟨⟨V₂, f₂⟩, o₂⟩
  subst hU₁
  subst hU₂
  let U := V₂
  let ψ := pointedTorsorIso G.val y₁.base.fiber y₂.base.fiber s₁g hs₁g s₂ hs₂
  let baseHom : y₁.base ⟶ y₂.base :=
    ⟨𝟙 _, ψ ≫ (QuotientStack.pullbackIdIso U).inv.app y₂.base.fiber⟩
  haveI : IsIso baseHom := by
    haveI : IsGroupoid ((quotientSlice G.val.X (Over.mk (𝟙 B))).obj ⟨op y₁.base.base⟩) :=
      inferInstanceAs (IsGroupoid (QuotientStackObj G.val.X (Over.mk (𝟙 B)) y₁.base.base))
    exact isIso_of_base_eq_id baseHom rfl
  let V₂_pull : CoherentEquivariantMaps G.val F.action ((torsorTotalSpace G.val).obj y₁.base) :=
    ((coherentEquivariantMapsFunctor G.val F.action).map
      ((torsorTotalSpace G.val).map baseHom).op).toFunctor.obj y₂.fiber
  have hEvalEq : coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y₁.base)
      U s₁g V₂_pull =
    coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y₂.base)
      U s₂ y₂.fiber := by
    have hsψ : s₁g ≫ ψ.u = s₂ := pointedTorsorIso_section G.val y₁.base.fiber y₂.base.fiber s₁g hs₁g s₂ hs₂
    have hId : ((QuotientStack.pullbackIdIso U).inv.app y₂.base.fiber).u ≫
        Limits.pullback.fst y₂.base.fiber.π (𝟙 U) = 𝟙 y₂.base.fiber.E :=
      congrArg QuotientStackHom.u ((QuotientStack.pullbackIdIso U).inv_hom_id_app y₂.base.fiber)
    have hMap : s₁g ≫ ((torsorTotalSpace G.val).map baseHom).hom = s₂ := by
      change s₁g ≫ (ψ.u ≫ ((QuotientStack.pullbackIdIso U).inv.app y₂.base.fiber).u) ≫
        Limits.pullback.fst y₂.base.fiber.π (𝟙 U) = s₂
      calc s₁g ≫ (ψ.u ≫ ((QuotientStack.pullbackIdIso U).inv.app y₂.base.fiber).u) ≫
            Limits.pullback.fst y₂.base.fiber.π (𝟙 U)
          = s₁g ≫ ψ.u ≫ (((QuotientStack.pullbackIdIso U).inv.app y₂.base.fiber).u ≫
            Limits.pullback.fst y₂.base.fiber.π (𝟙 U)) := congrArg (s₁g ≫ ·) (Category.assoc ψ.u _ _)
        _ = s₁g ≫ ψ.u ≫ 𝟙 y₂.base.fiber.E := by rw [hId]
        _ = s₂ := by rw [Category.comp_id]; exact hsψ
    exact congrArg (fun (k : U ⟶ y₂.base.fiber.E) =>
      coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y₂.base) U k y₂.fiber) hMap
  have heval : coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y₁.base)
      U s₁g y₁.fiber ≅
    coherentEquivariantMap_at G.val F.action ((torsorTotalSpace G.val).obj y₁.base)
      U s₁g V₂_pull :=
    he₁g ≪≫ he₂.symm ≪≫ eqToIso hEvalEq.symm
  haveI : IsFppfGTorsor (G := G.val.X) (E := ((torsorTotalSpace G.val).obj y₁.base).X)
      y₁.base.fiber.π := y₁.base.fiber.isTorsor
  obtain ⟨eV⟩ := coherentEquivariantMaps_iso_of_eval_iso G.val F.stack.property.1 F.action
    ((torsorTotalSpace G.val).obj y₁.base) y₁.base.fiber.π s₁g hs₁g y₁.fiber V₂_pull heval
  exact ⟨coGrothendieck_isoMk (asIso baseHom) eV⟩


end HodgeAtoms.Stack
