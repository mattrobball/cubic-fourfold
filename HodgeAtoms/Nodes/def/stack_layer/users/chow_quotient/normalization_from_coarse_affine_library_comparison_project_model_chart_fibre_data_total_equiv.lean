module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.two_fibre_product_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverComp
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Representability.EquivalenceOverCompare
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverEssentiallySmall
import StacksFrontier.CategoryTheory.Sites.Stack.SquareCocone

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A functor over the base site that is an equivalence of categories and whose source and
target structure functors are fibred in groupoids is the forward morphism of an equivalence
over the site. -/
private theorem equivalenceOverOfEquivalence {𝒮 𝒯 : Type (u + 1)} [Category.{u} 𝒮] [Category.{u} 𝒯]
    {𝒞 : Type (u + 1)} [Category.{u} 𝒞] {p : 𝒮 ⥤ 𝒞} {q : 𝒯 ⥤ 𝒞} (F : 𝒮 ⥤ 𝒯)
    (hF : F ⋙ q = p) (hp : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p)) (hq : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids q))
    [F.IsEquivalence] :
    ∃ E : Stacks.StacksRepresentableCFG.EquivalenceOver p q, E.hom.functor = F := by
  obtain ⟨G, hG, η, ε, hη, hε⟩ :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.isEquivalence_over p q hp hq F hF inferInstance
  refine ⟨Stacks.StacksRepresentableCFG.EquivalenceOver.ofFunctorIsEquivalenceOver hF
    { inv := G, inv_over := hG, unitIso := η, counitIso := ε, unit_vertical := ?_,
      counit_vertical := ?_ }, rfl⟩
  · intro x
    have hx : p.obj ((F ⋙ G).obj x) = p.obj x := by
      have h := congrArg (fun H : 𝒮 ⥤ 𝒞 => H.obj x)
        (show (F ⋙ G) ⋙ p = p by rw [Functor.assoc, hG, hF])
      exact h
    rw [hx]; exact hη x
  · intro y
    have hy : q.obj ((G ⋙ F).obj y) = q.obj y := by
      have h := congrArg (fun H : 𝒯 ⥤ 𝒞 => H.obj y)
        (show (G ⋙ F) ⋙ q = q by rw [Functor.assoc, hF, hG])
      exact h
    rw [hy]; exact hε y

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- Reindexing the first leg of a 2-fibre product over a base along a natural isomorphism
of functors over the base (not assumed vertical) is an equivalence over the base: the
object component is adjusted by a lift in the fibred first factor. -/
private theorem exists_equivalenceOver_twoFibreProductOver_mapFst
    {𝒞 : Type u₁} [Category.{v₁} 𝒞] {𝒳 : Type u₂} [Category.{v₂} 𝒳]
    {𝒴 : Type u₃} [Category.{v₃} 𝒴] {𝒵 : Type u₄} [Category.{v₄} 𝒵]
    {p𝒳 : 𝒳 ⥤ 𝒞} {p𝒴 : 𝒴 ⥤ 𝒞} {p𝒵 : 𝒵 ⥤ 𝒞} (hp𝒳 : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids p𝒳))
    {F G : 𝒳 ⥤ 𝒵} {H : 𝒴 ⥤ 𝒵} (hF : F ⋙ p𝒵 = p𝒳) (hG : G ⋙ p𝒵 = p𝒳)
    (hH : H ⋙ p𝒵 = p𝒴) (α : F ≅ G) :
    ∃ E : Stacks.StacksRepresentableCFG.EquivalenceOver
        (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor p𝒳 p𝒴 p𝒵 F H)
        (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor p𝒳 p𝒴 p𝒵 G H),
      Nonempty (E.hom.functor ⋙ Stacks.CategoryTheory.TwoFibreProductOver.fst p𝒳 p𝒴 p𝒵 G H ≅
        Stacks.CategoryTheory.TwoFibreProductOver.fst p𝒳 p𝒴 p𝒵 F H) ∧
      E.hom.functor ⋙ Stacks.CategoryTheory.TwoFibreProductOver.snd p𝒳 p𝒴 p𝒵 G H =
        Stacks.CategoryTheory.TwoFibreProductOver.snd p𝒳 p𝒴 p𝒵 F H := by
  have mkΦ : ∀ {F G : 𝒳 ⥤ 𝒵} (hF : F ⋙ p𝒵 = p𝒳) (hG : G ⋙ p𝒵 = p𝒳) (α : F ≅ G),
      ∃ (Φ : Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 F H ⥤ Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 G H)
        (baseEq : ∀ w, (Φ.obj w).base = w.base) (yEq : ∀ w, (Φ.obj w).y = w.y)
        (hx' : ∀ w, p𝒳.obj (Φ.obj w).x = w.base) (χw : ∀ w, (Φ.obj w).x ⟶ w.x),
        (∀ w, p𝒳.IsHomLift ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
          eqToIso hG).hom.app w.x) (χw w)) ∧
        (∀ w, IsIso (χw w)) ∧
        (∀ w, (Φ.obj w).iso.hom = (α.app (Φ.obj w).x).inv ≫ F.map (χw w) ≫ w.iso.hom ≫
          eqToHom (congrArg H.obj (yEq w).symm)) ∧
        (∀ {w w'} (φ : w ⟶ w'), (Φ.map φ).hbase =
          eqToHom (baseEq w) ≫ φ.hbase ≫ eqToHom (baseEq w').symm) ∧
        (∀ {w w'} (φ : w ⟶ w'), (Φ.map φ).b =
          eqToHom (yEq w) ≫ φ.b ≫ eqToHom (yEq w').symm) ∧
        (∀ {w w'} (φ : w ⟶ w'), (Φ.map φ).a ≫ χw w' = χw w ≫ φ.a) ∧
        (∀ {w w'} (φ : w ⟶ w'), p𝒳.map (Φ.map φ).a =
          eqToHom (hx' w) ≫ φ.hbase ≫ eqToHom (hx' w').symm) := by
    intro F G hF hG α
    let β : p𝒳 ≅ p𝒳 := eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG
    have hβ : ∀ x, eqToHom (Functor.congr_obj hF x) ≫ β.hom.app x =
        p𝒵.map (α.hom.app x) ≫ eqToHom (Functor.congr_obj hG x) := by
      intro x; simp [β, eqToHom_app]
    have hβinv : ∀ x, eqToHom (Functor.congr_obj hG x) ≫ β.inv.app x =
        p𝒵.map (α.inv.app x) ≫ eqToHom (Functor.congr_obj hF x) := by
      intro x; simp [β, eqToHom_app]
    have hαinv : ∀ x, p𝒵.map (α.inv.app x) =
        eqToHom (Functor.congr_obj hG x) ≫ β.inv.app x ≫
          eqToHom (Functor.congr_obj hF x).symm := by
      intro x
      calc p𝒵.map (α.inv.app x)
          = (p𝒵.map (α.inv.app x) ≫ eqToHom (Functor.congr_obj hF x)) ≫
              eqToHom (Functor.congr_obj hF x).symm := by simp [eqToHom_trans]
        _ = eqToHom (Functor.congr_obj hG x) ≫ β.inv.app x ≫
              eqToHom (Functor.congr_obj hF x).symm := by
            rw [← hβinv x]; simp [Category.assoc]
    have hαinv' : ∀ x, p𝒵.map (α.app x).inv =
        eqToHom (Functor.congr_obj hG x) ≫ β.inv.app x ≫
          eqToHom (Functor.congr_obj hF x).symm := fun x => hαinv x
    choose x₁ χ hχ using fun x => hp𝒳.exists_lift (β.hom.app x) x rfl
    have hχiso : ∀ x, IsIso (χ x) := fun x => by
      haveI := hχ x
      exact hp𝒳.isIso_of_isHomLift_isIso (β.hom.app x) (χ x)
    have hx' : ∀ w : Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 F H, p𝒳.obj (x₁ w.x) = w.base := fun w =>
      (IsHomLift.domain_eq p𝒳 (β.hom.app w.x) (χ w.x)).trans w.hx
    have hφvert : ∀ w : Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 F H, p𝒵.IsHomLift (𝟙 w.base)
        ((α.app (x₁ w.x)).symm ≪≫ F.mapIso (asIso (χ w.x)) ≪≫ w.iso).hom := by
      intro w
      haveI := hχ w.x
      haveI := w.vertical
      have hfacχ := IsHomLift.fac' p𝒳 (β.hom.app w.x) (χ w.x)
      have hfacw := IsHomLift.fac' p𝒵 (𝟙 w.base) w.iso.hom
      have hβnat := β.hom.naturality (χ w.x)
      rw [hfacχ] at hβnat
      refine IsHomLift.of_fac' p𝒵 (𝟙 w.base) _ ?_ ?_ ?_
      · exact (Functor.congr_obj hG (x₁ w.x)).trans (hx' w)
      · exact (Functor.congr_obj hH w.y).trans w.hy
      · have hc := Functor.congr_hom hF (χ w.x)
        simp only [Functor.comp_map] at hc
        have hβnat_inv : β.inv.app (x₁ w.x) ≫ p𝒳.map (χ w.x) =
            p𝒳.map (χ w.x) ≫ β.inv.app w.x := by
          show (β.app (x₁ w.x)).inv ≫ p𝒳.map (χ w.x) = p𝒳.map (χ w.x) ≫ (β.app w.x).inv
          rw [Iso.inv_comp_eq, ← Category.assoc (β.app (x₁ w.x)).hom (p𝒳.map (χ w.x))
            (β.app w.x).inv]
          show p𝒳.map (χ w.x) = (β.hom.app (x₁ w.x) ≫ p𝒳.map (χ w.x)) ≫ β.inv.app w.x
          rw [← β.hom.naturality (χ w.x), Category.assoc]
          simp only [Iso.hom_inv_id_app, Category.comp_id]
        simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Functor.map_comp,
          hfacw, hc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
        rw [hαinv' (x₁ w.x)]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        rw [eqToHom_refl]
        simp only [Category.id_comp, Category.comp_id]
        rw [← Category.assoc (β.inv.app (x₁ w.x)) (p𝒳.map (χ w.x)), hβnat_inv, hfacχ]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
        rw [eqToHom_refl]
        simp only [Category.id_comp, Category.comp_id, Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc, eqToHom_trans_assoc,
          eqToHom_trans]
    have hex : ∀ {w w' : Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 F H} (φ : w ⟶ w'), ∃! fx' : x₁ w.x ⟶ x₁ w'.x,
        p𝒳.map fx' = eqToHom (hx' w) ≫ φ.hbase ≫ eqToHom (hx' w').symm ∧
          fx' ≫ χ w'.x = χ w.x ≫ φ.a := by
      intro w w' φ
      haveI := φ.ha
      haveI := hχ w.x
      haveI := hχ w'.x
      have hfac : (eqToHom (hx' w) ≫ φ.hbase ≫ eqToHom (hx' w').symm) ≫ p𝒳.map (χ w'.x) =
          p𝒳.map (χ w.x ≫ φ.a) := by
        have hβnat := β.hom.naturality φ.a
        rw [IsHomLift.fac' p𝒳 φ.hbase φ.a] at hβnat
        have hβnat' : eqToHom (w.hx) ≫ φ.hbase ≫ eqToHom (w'.hx).symm ≫ β.hom.app w'.x =
            β.hom.app w.x ≫ eqToHom (w.hx) ≫ φ.hbase ≫ eqToHom (w'.hx).symm := by
          calc eqToHom (w.hx) ≫ φ.hbase ≫ eqToHom (w'.hx).symm ≫ β.hom.app w'.x
              = (eqToHom (w.hx) ≫ φ.hbase ≫ eqToHom (w'.hx).symm) ≫ β.hom.app w'.x := by
                simp only [Category.assoc]
            _ = β.hom.app w.x ≫ eqToHom (w.hx) ≫ φ.hbase ≫ eqToHom (w'.hx).symm := hβnat
        calc (eqToHom (hx' w) ≫ φ.hbase ≫ eqToHom (hx' w').symm) ≫ p𝒳.map (χ w'.x)
            = eqToHom (hx' w) ≫ eqToHom (w.hx).symm ≫
                (eqToHom (w.hx) ≫ φ.hbase ≫ eqToHom (w'.hx).symm ≫ β.hom.app w'.x) ≫
                eqToHom (IsHomLift.codomain_eq p𝒳 (β.hom.app w'.x) (χ w'.x)).symm := by
              rw [IsHomLift.fac' p𝒳 (β.hom.app w'.x) (χ w'.x)]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
          _ = eqToHom (hx' w) ≫ eqToHom (w.hx).symm ≫
                (β.hom.app w.x ≫ eqToHom (w.hx) ≫ φ.hbase ≫ eqToHom (w'.hx).symm) ≫
                eqToHom (IsHomLift.codomain_eq p𝒳 (β.hom.app w'.x) (χ w'.x)).symm :=
              congrArg (fun F => eqToHom (hx' w) ≫ eqToHom (w.hx).symm ≫ F ≫
                eqToHom (IsHomLift.codomain_eq p𝒳 (β.hom.app w'.x) (χ w'.x)).symm) hβnat'
          _ = p𝒳.map (χ w.x ≫ φ.a) := by
              rw [Functor.map_comp, IsHomLift.fac' p𝒳 (β.hom.app w.x) (χ w.x),
                IsHomLift.fac' p𝒳 φ.hbase φ.a]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
                Category.id_comp, Category.comp_id]
      exact hp𝒳.unique_lift (χ w'.x) (χ w.x ≫ φ.a) _ hfac
    choose fx' hfx'map hfx'comp using fun {w w' : Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 F H} (φ : w ⟶ w') => (hex φ).exists
    refine ⟨⟨fun w => Stacks.CategoryTheory.TwoFibreProductOver.mk w.base (x₁ w.x) w.y (hx' w) w.hy
        ((α.app (x₁ w.x)).symm ≪≫ F.mapIso (asIso (χ w.x)) ≪≫ w.iso) (hφvert w),
      fun {w w'} φ => Stacks.CategoryTheory.TwoFibreProductOver.Hom.mk
        (P := Stacks.CategoryTheory.TwoFibreProductOver.mk w.base (x₁ w.x) w.y (hx' w) w.hy
          ((α.app (x₁ w.x)).symm ≪≫ F.mapIso (asIso (χ w.x)) ≪≫ w.iso) (hφvert w))
        (Q := Stacks.CategoryTheory.TwoFibreProductOver.mk w'.base (x₁ w'.x) w'.y (hx' w') w'.hy
          ((α.app (x₁ w'.x)).symm ≪≫ F.mapIso (asIso (χ w'.x)) ≪≫ w'.iso) (hφvert w'))
        φ.hbase (fx' φ) φ.b
        (IsHomLift.of_fac' p𝒳 φ.hbase (fx' φ) (hx' w) (hx' w') (hfx'map φ)) φ.hb (by
          have hαnat := α.hom.naturality (fx' φ)
          have hαinv2 : (α.app (x₁ w.x)).inv ≫ F.map (fx' φ) =
              G.map (fx' φ) ≫ (α.app (x₁ w'.x)).inv := by
            rw [Iso.inv_comp_eq]
            calc F.map (fx' φ)
                = (F.map (fx' φ) ≫ (α.app (x₁ w'.x)).hom) ≫ (α.app (x₁ w'.x)).inv := by simp
              _ = ((α.app (x₁ w.x)).hom ≫ G.map (fx' φ)) ≫ (α.app (x₁ w'.x)).inv :=
                  congrArg (· ≫ (α.app (x₁ w'.x)).inv) hαnat
              _ = (α.app (x₁ w.x)).hom ≫ G.map (fx' φ) ≫ (α.app (x₁ w'.x)).inv :=
                  Category.assoc ..
          calc G.map (fx' φ) ≫ ((α.app (x₁ w'.x)).symm ≪≫ F.mapIso (asIso (χ w'.x)) ≪≫ w'.iso).hom
              = (G.map (fx' φ) ≫ (α.app (x₁ w'.x)).inv) ≫ F.map (χ w'.x) ≫ w'.iso.hom := by
                simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom,
                  Functor.map_comp, Category.assoc]
            _ = ((α.app (x₁ w.x)).inv ≫ F.map (fx' φ)) ≫ F.map (χ w'.x) ≫ w'.iso.hom :=
                congrArg (· ≫ F.map (χ w'.x) ≫ w'.iso.hom) hαinv2.symm
            _ = (α.app (x₁ w.x)).inv ≫ F.map (fx' φ) ≫ F.map (χ w'.x) ≫ w'.iso.hom := by
                simp only [Category.assoc]
            _ = (α.app (x₁ w.x)).inv ≫ F.map (χ w.x) ≫ w.iso.hom ≫ H.map φ.b := by
                rw [← Category.assoc (F.map (fx' φ)) (F.map (χ w'.x)) w'.iso.hom,
                  ← Functor.map_comp, hfx'comp φ, Functor.map_comp,
                  Category.assoc (F.map (χ w.x)) (F.map φ.a) w'.iso.hom, φ.w]
            _ = ((α.app (x₁ w.x)).symm ≪≫ F.mapIso (asIso (χ w.x)) ≪≫ w.iso).hom ≫ H.map φ.b := by
                simp),
      by
        intro w
        apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
        · exact (hex (𝟙 w)).unique ⟨hfx'map (𝟙 w), hfx'comp (𝟙 w)⟩
            ⟨by show p𝒳.map (𝟙 (x₁ w.x)) = eqToHom (hx' w) ≫ Stacks.CategoryTheory.TwoFibreProductOver.Hom.hbase (𝟙 w) ≫ eqToHom (hx' w).symm
                simp,
             by simp [hfx'comp (𝟙 w)]⟩
        · rfl,
      by
        intro w w' w'' φ ψ
        apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
        · exact (hex (φ ≫ ψ)).unique ⟨hfx'map (φ ≫ ψ), hfx'comp (φ ≫ ψ)⟩
            ⟨by
              show p𝒳.map (fx' φ ≫ fx' ψ) = eqToHom (hx' w) ≫ (φ ≫ ψ).hbase ≫ eqToHom (hx' w'').symm
              rw [Functor.map_comp, hfx'map φ, hfx'map ψ]
              simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans,
                Stacks.CategoryTheory.TwoFibreProductOver.comp_hbase]
              rw [eqToHom_refl]
              simp only [Category.id_comp, Category.comp_id, Category.assoc, eqToHom_trans_assoc,
                eqToHom_trans],
             by
              calc (fx' φ ≫ fx' ψ) ≫ χ w''.x = fx' φ ≫ (fx' ψ ≫ χ w''.x) := Category.assoc ..
                _ = fx' φ ≫ (χ w'.x ≫ ψ.a) := congrArg (fx' φ ≫ ·) (hfx'comp ψ)
                _ = (fx' φ ≫ χ w'.x) ≫ ψ.a := (Category.assoc ..).symm
                _ = (χ w.x ≫ φ.a) ≫ ψ.a := congrArg (· ≫ ψ.a) (hfx'comp φ)
                _ = χ w.x ≫ (φ.a ≫ ψ.a) := Category.assoc ..⟩
        · rfl ⟩, fun _ => rfl, fun _ => rfl, hx', fun w => χ w.x, fun w => hχ w.x,
      fun w => hχiso w.x, fun w => by simp, fun φ => by simp, fun φ => by simp,
      fun φ => hfx'comp φ, fun φ => hfx'map φ⟩
  obtain ⟨Φ, baseEqΦ, yEqΦ, hx'Φ, χΦ, hχΦlift, hχΦiso, hisoΦ, hhbaseΦ, hbΦ, hcompΦ, hmapΦ⟩ :=
    mkΦ hF hG α
  obtain ⟨Ψ, baseEqΨ, yEqΨ, hx'Ψ, χΨ, hχΨlift, hχΨiso, hisoΨ, hhbaseΨ, hbΨ, hcompΨ, hmapΨ⟩ :=
    mkΦ hG hF α.symm
  have hβsymm : ∀ x, (eqToIso hG.symm ≪≫ Functor.isoWhiskerRight α.symm p𝒵 ≪≫
        eqToIso hF).hom.app x =
      (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG).inv.app x := by
    intro x; simp [eqToHom_app]
  have hcompvert : ∀ w, p𝒳.IsHomLift (𝟙 w.base) (χΨ (Φ.obj w) ≫ χΦ w) := by
    intro w
    haveI := hχΨlift (Φ.obj w)
    haveI := hχΦlift w
    refine IsHomLift.of_fac' p𝒳 (𝟙 w.base) _ ?_ w.hx ?_
    · exact (hx'Ψ (Φ.obj w)).trans (baseEqΦ w)
    · have hfacΨ := IsHomLift.fac' p𝒳
          ((eqToIso hG.symm ≪≫ Functor.isoWhiskerRight α.symm p𝒵 ≪≫ eqToIso hF).hom.app
            (Φ.obj w).x) (χΨ (Φ.obj w))
      simp only [hβsymm] at hfacΨ
      have hfacΦ := IsHomLift.fac' p𝒳
          ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG).hom.app w.x) (χΦ w)
      have hβnat_inv : (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).inv.app (Φ.obj w).x ≫ p𝒳.map (χΦ w) =
          p𝒳.map (χΦ w) ≫ (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).inv.app w.x := by
        show ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).app (Φ.obj w).x).inv ≫ p𝒳.map (χΦ w) =
          p𝒳.map (χΦ w) ≫ ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).app w.x).inv
        rw [Iso.inv_comp_eq,
          ← Category.assoc ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).app (Φ.obj w).x).hom (p𝒳.map (χΦ w))
            ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG).app w.x).inv]
        show p𝒳.map (χΦ w) = ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).hom.app (Φ.obj w).x ≫ p𝒳.map (χΦ w)) ≫
          (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG).inv.app w.x
        rw [← (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
          eqToIso hG).hom.naturality (χΦ w), Category.assoc]
        simp only [Iso.hom_inv_id_app, Category.comp_id]
      simp only [Functor.map_comp, hfacΨ, Category.assoc, eqToHom_refl, Category.id_comp]
      rw [hβnat_inv, hfacΦ]
      simp only [Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
        Iso.hom_inv_id_app, eqToHom_trans, eqToHom_trans_assoc]
  have hcompvert' : ∀ w, p𝒳.IsHomLift (𝟙 w.base) (χΦ (Ψ.obj w) ≫ χΨ w) := by
    intro w
    haveI := hχΦlift (Ψ.obj w)
    haveI := hχΨlift w
    refine IsHomLift.of_fac' p𝒳 (𝟙 w.base) _ ?_ w.hx ?_
    · exact (hx'Φ (Ψ.obj w)).trans (baseEqΨ w)
    · have hfacΦ := IsHomLift.fac' p𝒳
          ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG).hom.app
            (Ψ.obj w).x) (χΦ (Ψ.obj w))
      have hfacΨ := IsHomLift.fac' p𝒳
          ((eqToIso hG.symm ≪≫ Functor.isoWhiskerRight α.symm p𝒵 ≪≫ eqToIso hF).hom.app w.x)
          (χΨ w)
      simp only [hβsymm] at hfacΨ
      have hβnat_inv' : (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).hom.app (Ψ.obj w).x ≫ p𝒳.map (χΨ w) =
          p𝒳.map (χΨ w) ≫ (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
            eqToIso hG).hom.app w.x := by
        calc (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG).hom.app
              (Ψ.obj w).x ≫ p𝒳.map (χΨ w)
            = ((eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
                eqToIso hG).hom.app (Ψ.obj w).x ≫ p𝒳.map (χΨ w)) ≫
              (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
                eqToIso hG).inv.app w.x ≫
              (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫ eqToIso hG).hom.app w.x := by
              simp
          _ = p𝒳.map (χΨ w) ≫ (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
                eqToIso hG).hom.app w.x := by
              rw [← (eqToIso hF.symm ≪≫ Functor.isoWhiskerRight α p𝒵 ≪≫
                eqToIso hG).hom.naturality (χΨ w)]
              simp
      simp only [Functor.map_comp, hfacΦ, Category.assoc, eqToHom_refl, Category.id_comp]
      rw [hβnat_inv', hfacΨ]
      simp only [Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id,
        Iso.inv_hom_id_app, eqToHom_trans, eqToHom_trans_assoc]
  have hw : ∀ w, F.map (((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).symm.hom) ≫
        (Ψ.obj (Φ.obj w)).iso.hom =
      w.iso.hom ≫ H.map ((eqToIso ((yEqΨ (Φ.obj w)).trans (yEqΦ w))).symm.hom) := by
    intro w
    have hαnat := α.hom.naturality (χΨ (Φ.obj w))
    haveI := hχΨiso (Φ.obj w)
    haveI := hχΦiso w
    have key : F.map (inv (χΨ (Φ.obj w))) ≫ α.hom.app (Ψ.obj (Φ.obj w)).x ≫
        G.map (χΨ (Φ.obj w)) ≫ (α.app (Φ.obj w).x).inv = 𝟙 _ := by
      rw [← Category.assoc (α.hom.app (Ψ.obj (Φ.obj w)).x) (G.map (χΨ (Φ.obj w)))
        (α.app (Φ.obj w).x).inv, ← hαnat]
      simp only [← Category.assoc, ← Functor.map_comp]
      simp
    calc F.map (((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).symm.hom) ≫
          (Ψ.obj (Φ.obj w)).iso.hom
        = F.map (inv (χΦ w)) ≫ F.map (inv (χΨ (Φ.obj w))) ≫
            (α.app (Ψ.obj (Φ.obj w)).x).hom ≫ G.map (χΨ (Φ.obj w)) ≫
            (α.app (Φ.obj w).x).inv ≫ F.map (χΦ w) ≫ w.iso.hom ≫
            eqToHom (congrArg H.obj (yEqΦ w).symm) ≫
            eqToHom (congrArg H.obj (yEqΨ (Φ.obj w)).symm) := by
          rw [hisoΨ (Φ.obj w), hisoΦ w]
          simp only [Iso.app, Iso.symm_inv, Iso.symm_hom, Iso.trans_inv, asIso_inv, asIso_hom,
            Functor.map_comp, Category.assoc]
      _ = F.map (inv (χΦ w)) ≫ (F.map (inv (χΨ (Φ.obj w))) ≫
            (α.app (Ψ.obj (Φ.obj w)).x).hom ≫ G.map (χΨ (Φ.obj w)) ≫
            (α.app (Φ.obj w).x).inv) ≫ F.map (χΦ w) ≫ w.iso.hom ≫
            eqToHom (congrArg H.obj (yEqΦ w).symm) ≫
            eqToHom (congrArg H.obj (yEqΨ (Φ.obj w)).symm) := by
          simp only [Category.assoc]
      _ = F.map (inv (χΦ w)) ≫ 𝟙 _ ≫ F.map (χΦ w) ≫ w.iso.hom ≫
            eqToHom (congrArg H.obj (yEqΦ w).symm) ≫
            eqToHom (congrArg H.obj (yEqΨ (Φ.obj w)).symm) :=
          congrArg (fun m => F.map (inv (χΦ w)) ≫ m ≫ F.map (χΦ w) ≫ w.iso.hom ≫
            eqToHom (congrArg H.obj (yEqΦ w).symm) ≫
            eqToHom (congrArg H.obj (yEqΨ (Φ.obj w)).symm)) key
      _ = w.iso.hom ≫ H.map ((eqToIso ((yEqΨ (Φ.obj w)).trans (yEqΦ w))).symm.hom) := by
          simp only [← Category.assoc, ← Functor.map_comp]
          simp [eqToHom_trans, eqToHom_map]
  have hw' : ∀ w, G.map (((asIso (χΦ (Ψ.obj w))).trans (asIso (χΨ w))).hom) ≫ w.iso.hom =
      (Φ.obj (Ψ.obj w)).iso.hom ≫
        H.map ((eqToIso ((yEqΦ (Ψ.obj w)).trans (yEqΨ w))).hom) := by
    intro w
    have hαnat := α.hom.naturality (χΦ (Ψ.obj w))
    have hαinv2 : (α.app (Φ.obj (Ψ.obj w)).x).inv ≫ F.map (χΦ (Ψ.obj w)) =
        G.map (χΦ (Ψ.obj w)) ≫ (α.app (Ψ.obj w).x).inv := by
      rw [Iso.inv_comp_eq]
      calc F.map (χΦ (Ψ.obj w))
          = (F.map (χΦ (Ψ.obj w)) ≫ (α.app (Ψ.obj w).x).hom) ≫ (α.app (Ψ.obj w).x).inv := by simp
        _ = ((α.app (Φ.obj (Ψ.obj w)).x).hom ≫ G.map (χΦ (Ψ.obj w))) ≫
            (α.app (Ψ.obj w).x).inv :=
            congrArg (· ≫ (α.app (Ψ.obj w).x).inv) hαnat
        _ = (α.app (Φ.obj (Ψ.obj w)).x).hom ≫ G.map (χΦ (Ψ.obj w)) ≫ (α.app (Ψ.obj w).x).inv :=
            Category.assoc ..
    calc G.map (((asIso (χΦ (Ψ.obj w))).trans (asIso (χΨ w))).hom) ≫ w.iso.hom
        = G.map (χΦ (Ψ.obj w)) ≫ G.map (χΨ w) ≫ w.iso.hom ≫
            eqToHom (congrArg H.obj (yEqΨ w).symm) ≫
            eqToHom (congrArg H.obj (yEqΦ (Ψ.obj w)).symm) ≫
            H.map (eqToHom ((yEqΦ (Ψ.obj w)).trans (yEqΨ w))) := by
          simp only [Iso.trans_hom, asIso_hom, Functor.map_comp, Category.assoc, eqToHom_map,
            eqToHom_trans_assoc, eqToHom_trans]
          rw [eqToHom_refl]
          simp only [Category.comp_id]
      _ = (α.app (Φ.obj (Ψ.obj w)).x).inv ≫ F.map (χΦ (Ψ.obj w)) ≫
            (α.app (Ψ.obj w).x).hom ≫ G.map (χΨ w) ≫ w.iso.hom ≫
            eqToHom (congrArg H.obj (yEqΨ w).symm) ≫
            eqToHom (congrArg H.obj (yEqΦ (Ψ.obj w)).symm) ≫
            H.map (eqToHom ((yEqΦ (Ψ.obj w)).trans (yEqΨ w))) := by
          have hpre : G.map (χΦ (Ψ.obj w)) = (α.app (Φ.obj (Ψ.obj w)).x).inv ≫
              F.map (χΦ (Ψ.obj w)) ≫ (α.app (Ψ.obj w).x).hom := by
            calc G.map (χΦ (Ψ.obj w))
                = (G.map (χΦ (Ψ.obj w)) ≫ (α.app (Ψ.obj w).x).inv) ≫
                  (α.app (Ψ.obj w).x).hom := by simp
              _ = ((α.app (Φ.obj (Ψ.obj w)).x).inv ≫ F.map (χΦ (Ψ.obj w))) ≫
                  (α.app (Ψ.obj w).x).hom :=
                  congrArg (· ≫ (α.app (Ψ.obj w).x).hom) hαinv2.symm
              _ = (α.app (Φ.obj (Ψ.obj w)).x).inv ≫ F.map (χΦ (Ψ.obj w)) ≫
                  (α.app (Ψ.obj w).x).hom := Category.assoc ..
          rw [hpre]
          simp only [Category.assoc]
      _ = (Φ.obj (Ψ.obj w)).iso.hom ≫ H.map ((eqToIso ((yEqΦ (Ψ.obj w)).trans (yEqΨ w))).hom) := by
          rw [hisoΦ (Ψ.obj w), hisoΨ w]
          simp only [Iso.app, Iso.symm_inv, Iso.symm_hom, Category.assoc, eqToHom_trans,
            eqToHom_map, CategoryTheory.eqToIso.hom]
  let hunitIso : 𝟭 (Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 F H) ≅ Φ ⋙ Ψ :=
    NatIso.ofComponents (fun w => Stacks.CategoryTheory.TwoFibreProductOver.isoMkVertical
      ((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).symm
      (eqToIso ((yEqΨ (Φ.obj w)).trans (yEqΦ w))).symm
      (by
        haveI := hcompvert w
        have h := IsHomLift.lift_id_inv_isIso p𝒳 w.base (χΨ (Φ.obj w) ≫ χΦ w)
        simpa [IsIso.inv_comp] using h)
      (by
        refine IsHomLift.of_fac' p𝒴 (𝟙 w.base) _ w.hy ?_ ?_
        · exact ((Ψ.obj (Φ.obj w)).hy.trans (baseEqΨ (Φ.obj w))).trans (baseEqΦ w)
        · simp [eqToHom_trans, eqToHom_map])
      (hw w)) (by
      intro w w' φ
      apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
      · haveI := hχΨiso (Φ.obj w')
        haveI := hχΦiso w'
        rw [← cancel_mono (χΨ (Φ.obj w') ≫ χΦ w')]
        calc (φ.a ≫ ((asIso (χΨ (Φ.obj w'))).trans (asIso (χΦ w'))).symm.hom) ≫
              (χΨ (Φ.obj w') ≫ χΦ w')
            = φ.a := by simp
          _ = ((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).inv ≫
                (χΨ (Φ.obj w) ≫ χΦ w) ≫ φ.a := by simp
          _ = ((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).inv ≫
                ((χΨ (Φ.obj w) ≫ (Φ.map φ).a) ≫ χΦ w') := by
              rw [Category.assoc (χΨ (Φ.obj w)) (χΦ w) φ.a, ← hcompΦ φ,
                ← Category.assoc (χΨ (Φ.obj w)) ((Φ.map φ).a) (χΦ w')]
          _ = ((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).inv ≫
                (((Ψ.map (Φ.map φ)).a ≫ χΨ (Φ.obj w')) ≫ χΦ w') :=
              congrArg (fun m => ((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).inv ≫
                (m ≫ χΦ w')) (hcompΨ (Φ.map φ)).symm
          _ = (((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).symm.hom ≫
                (Ψ.map (Φ.map φ)).a) ≫ (χΨ (Φ.obj w') ≫ χΦ w') := by
              simp only [Iso.symm_hom, Category.assoc]
      · simp [hbΨ, hbΦ, eqToHom_trans])
  let hcounitIso : Ψ ⋙ Φ ≅ 𝟭 (Stacks.CategoryTheory.TwoFibreProductOver p𝒳 p𝒴 p𝒵 G H) :=
    NatIso.ofComponents (fun w => Stacks.CategoryTheory.TwoFibreProductOver.isoMkVertical
      ((asIso (χΦ (Ψ.obj w))).trans (asIso (χΨ w)))
      (eqToIso ((yEqΦ (Ψ.obj w)).trans (yEqΨ w)))
      (hcompvert' w)
      (by
        refine IsHomLift.of_fac' p𝒴 (𝟙 w.base) _ ?_ w.hy ?_
        · exact ((Φ.obj (Ψ.obj w)).hy.trans (baseEqΦ (Ψ.obj w))).trans (baseEqΨ w)
        · simp [eqToHom_trans, eqToHom_map])
      (hw' w)) (by
      intro w w' φ
      apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
      · rw [← cancel_epi (((asIso (χΦ (Ψ.obj w))).trans (asIso (χΨ w))).inv)]
        simp only [Iso.trans_inv, Iso.trans_hom, asIso_inv, asIso_hom, Category.assoc,
          Stacks.CategoryTheory.TwoFibreProductOver.comp_a, Functor.comp_map, Functor.id_map,
          Stacks.CategoryTheory.TwoFibreProductOver.isoMkVertical_hom_a]
        rw [← Category.assoc ((Φ.map (Ψ.map φ)).a) (χΦ (Ψ.obj w')) (χΨ w'),
          hcompΦ (Ψ.map φ), Category.assoc (χΦ (Ψ.obj w)) ((Ψ.map φ).a) (χΨ w'), hcompΨ φ]
      · simp [hbΦ, hbΨ, eqToHom_trans])
  refine ⟨⟨⟨Φ, ?_⟩, ⟨Ψ, ?_⟩, hunitIso, hcounitIso, ?_, ?_⟩, ?_, ?_⟩
  · refine CategoryTheory.Functor.ext baseEqΦ ?_
    intro w w' φ
    simp only [Functor.comp_map, Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor_map, hhbaseΦ φ, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl
  · refine CategoryTheory.Functor.ext baseEqΨ ?_
    intro w w' φ
    simp only [Functor.comp_map, Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor_map, hhbaseΨ φ, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl
  · apply Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom
    intro w
    exact Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor_isHomLift _ (𝟙 w.base) (by
      show p𝒳.IsHomLift (𝟙 w.base) (((asIso (χΨ (Φ.obj w))).trans (asIso (χΦ w))).symm.hom)
      haveI := hcompvert w
      have h := IsHomLift.lift_id_inv_isIso p𝒳 w.base (χΨ (Φ.obj w) ≫ χΦ w)
      simpa [IsIso.inv_comp] using h)
  · apply Stacks.StacksRepresentableCFG.whiskerRight_eq_eqToHom
    intro w
    have hx : (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor p𝒳 p𝒴 p𝒵 G H).obj ((Ψ ⋙ Φ).obj w) =
        w.base := (baseEqΦ (Ψ.obj w)).trans (baseEqΨ w)
    refine (congrArg (fun U => (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor p𝒳 p𝒴 p𝒵 G H).IsHomLift
      (𝟙 U) (hcounitIso.hom.app w)) hx).mpr ?_
    exact Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor_isHomLift (hcounitIso.hom.app w) (𝟙 w.base) (by
      show p𝒳.IsHomLift (𝟙 w.base) (((asIso (χΦ (Ψ.obj w))).trans (asIso (χΨ w))).hom)
      simpa only [Iso.trans_hom, asIso_hom] using hcompvert' w)
  · exact ⟨NatIso.ofComponents (fun w => @asIso _ _ _ _ (χΦ w) (hχΦiso w)) (fun φ => hcompΦ φ)⟩
  · refine CategoryTheory.Functor.ext yEqΦ ?_
    intro w w' φ
    simp only [Functor.comp_map, Stacks.CategoryTheory.TwoFibreProductOver.snd_map, hbΦ φ, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
    rfl

/-- Transport of the chart fibre product to the project fibre product over `B`: for the
canonical chart `fB` (2-isomorphic over `B` to the restriction of `pHom`), the canonical
2-fibre product over `B` of `fB` with `ν`, transported along the equivalence `e` and the
identification `hiso` of the restriction of `νproj` with `e` followed by `ν`, is equivalent
over `B` to the restriction of the project 2-fibre product `S ×_W h_U`, and under this
equivalence the first projection of the canonical 2-fibre product (to the source of `fB`, the
scheme stack of `U` over `B`) corresponds to the restriction of the second projection of the
project 2-fibre product followed by the equivalence of the scheme stacks. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_total_equiv"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_total_equiv
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (hBU : B.Contains U)
    (𝒳ν : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (ν : 𝒳ν ⟶ StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (e : Bicategory.Equivalence
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS) 𝒳ν)
    (hiso : Nonempty (StacksBridge.toAlgebraicStackMap.{u, u} B _ hS hSAlg hAS h𝒳 hA νproj ≅
      e.hom ≫ ν))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (fB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) ⟶
      StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA)
    (eS : Stacks.StacksRepresentableCFG.EquivalenceOver
      ((StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p)
      ((Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p))
    (hisoB : Nonempty (eS.hom.functor ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom ≅
      cast (congrArg
          (fun 𝒴 : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
            (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) =>
            (StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.obj ⥤ 𝒴.val.obj)
          (StacksBridge.toAlgebraicStack_val B _ hS _ h𝒳 hA).symm)
        (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B _ hS pHom)))) :
    ∃ E : Stacks.StacksRepresentableCFG.EquivalenceOver
        ((StacksBridge.toCatFiberedInGroupoids B _ hS
          (StackOver.twoFibreProduct νproj pHom)).val.p)
        ((Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.twoFibreProductSquare
          B (Spec (CommRingCat.of K)) hS fB ν).pt.val.val.p),
      Nonempty (E.hom.functor ⋙
          Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.twoFibreProductSquare
              B (Spec (CommRingCat.of K)) hS fB ν).fst.hom ≅
        Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
              (StackOver.twoFibreProductSnd νproj pHom)) ⋙ eS.hom.functor) := by
  let rν := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (StacksBridge.toCatFiberedInGroupoidsMap B _ hS νproj)
  let rp := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
    (StacksBridge.toCatFiberedInGroupoidsMap B _ hS pHom)
  have hWval : (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val =
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS (W.W.toStackOver X) h𝒳 hA).val.val :=
    (congrArg Subtype.val (StacksBridge.toAlgebraicStack_val B _ hS _ h𝒳 hA)).symm
  have hSval : (StacksBridge.toCatFiberedInGroupoids B _ hS S).val =
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS).val.val :=
    (congrArg Subtype.val (StacksBridge.toAlgebraicStack_val B _ hS S hSAlg hAS)).symm
  have existsCastTarget : ∀ {𝒵₁ 𝒵₂ : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h : 𝒵₁ = 𝒵₂) {𝒳' : Type (u + 1)} [Category.{u} 𝒳'] {F : 𝒳' ⥤ 𝒵₂.obj}
      {p𝒳' : 𝒳' ⥤ Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (hF : F ⋙ 𝒵₂.p = p𝒳'),
      ∃ F' : 𝒳' ⥤ 𝒵₁.obj, HEq F' F ∧ F' ⋙ 𝒵₁.p = p𝒳' := by
    intro 𝒵₁ 𝒵₂ h 𝒳' _ F p𝒳' hF; subst h; exact ⟨F, HEq.refl F, hF⟩
  have existsCastSource : ∀ {𝒵₁ 𝒵₂ : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h : 𝒵₁ = 𝒵₂) {𝒯 : Type (u + 1)} [Category.{u} 𝒯] {F : 𝒵₂.obj ⥤ 𝒯}
      {p𝒯 : 𝒯 ⥤ Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS} (hF : F ⋙ p𝒯 = 𝒵₂.p),
      ∃ F' : 𝒵₁.obj ⥤ 𝒯, HEq F' F ∧ F' ⋙ p𝒯 = 𝒵₁.p := by
    intro 𝒵₁ 𝒵₂ h 𝒯 _ F p𝒯 hF; subst h; exact ⟨F, HEq.refl F, hF⟩
  obtain ⟨νfun, hνfun_heq, hνfun_over⟩ := existsCastTarget hWval
    (F := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor ν.hom) ν.hom.hom.w
  obtain ⟨fBfun, hfBfun_heq, hfBfun_over⟩ := existsCastTarget hWval
    (F := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom) fB.hom.hom.w
  obtain ⟨eFun, heFun_heq, heFun_over⟩ := existsCastSource hSval
    (F := Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom.hom) e.hom.hom.hom.w
  have transportIso : ∀ {𝒮₁ 𝒮₂ 𝒯₁ 𝒯₂ : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h𝒮 : 𝒮₁ = 𝒮₂) (h𝒯 : 𝒯₁ = 𝒯₂)
      {F₁ : 𝒮₁.obj ⥤ 𝒯₁.obj} {G₁ : 𝒮₁.obj ⥤ 𝒯₁.obj} {F₂ : 𝒮₂.obj ⥤ 𝒯₂.obj}
      {G₂ : 𝒮₂.obj ⥤ 𝒯₂.obj} (hF : HEq F₁ F₂) (hG : HEq G₁ G₂) (α : F₂ ≅ G₂), F₁ ≅ G₁ := by
    intro 𝒮₁ 𝒮₂ 𝒯₁ 𝒯₂ h𝒮 h𝒯 F₁ G₁ F₂ G₂ hF hG α
    subst h𝒮; subst h𝒯; cases eq_of_heq hF; cases eq_of_heq hG; exact α
  have compHEq : ∀ {𝒮₁ 𝒮₂ 𝒯₁ 𝒯₂ 𝒰₁ 𝒰₂ : BasedCategory.{u, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h𝒮 : 𝒮₁ = 𝒮₂) (h𝒯 : 𝒯₁ = 𝒯₂) (h𝒰 : 𝒰₁ = 𝒰₂)
      {F₁ : 𝒮₁.obj ⥤ 𝒯₁.obj} {G₁ : 𝒯₁.obj ⥤ 𝒰₁.obj} {F₂ : 𝒮₂.obj ⥤ 𝒯₂.obj} {G₂ : 𝒯₂.obj ⥤ 𝒰₂.obj}
      (hF : HEq F₁ F₂) (hG : HEq G₁ G₂), HEq (F₁ ⋙ G₁) (F₂ ⋙ G₂) := by
    intro 𝒮₁ 𝒮₂ 𝒯₁ 𝒯₂ 𝒰₁ 𝒰₂ h𝒮 h𝒯 h𝒰 F₁ G₁ F₂ G₂ hF hG
    subst h𝒮; subst h𝒯; subst h𝒰; cases eq_of_heq hF; cases eq_of_heq hG; exact HEq.refl _
  have castHEq : ∀ {𝒵₁ 𝒵₂ : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h : 𝒵₁ = 𝒵₂) {𝒳' : Type (u + 1)} [Category.{u} 𝒳'] {F : 𝒳' ⥤ 𝒵₁.obj},
      HEq (cast (congrArg (fun 𝒵 : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS) =>
        𝒳' ⥤ 𝒵.obj) h) F) F := by
    intro 𝒵₁ 𝒵₂ h 𝒳' _ F; subst h; exact HEq.refl F
  obtain ⟨α⟩ := hiso
  have hisoAlg : (StacksBridge.toAlgebraicStackMap B _ hS hSAlg hAS h𝒳 hA νproj).hom.hom.toFunctor ≅
      Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom.hom ⋙ Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor ν.hom :=
    Stacks.CategoryTheory.CatFiberedInGroupoids.underlyingIso ⟨α.hom.hom, α.inv.hom,
      congrArg (fun β => β.hom) α.hom_inv_id, congrArg (fun β => β.hom) α.inv_hom_id⟩
  have heqHomToFunctor : ∀ {𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ : Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h𝒳 : 𝒳₁ = 𝒳₂) (h𝒴 : 𝒴₁ = 𝒴₂) {f₁ : 𝒳₁ ⟶ 𝒴₁} {f₂ : 𝒳₂ ⟶ 𝒴₂} (h : HEq f₁ f₂),
      HEq f₁.hom.toFunctor f₂.hom.toFunctor := by
    intro 𝒳₁ 𝒳₂ 𝒴₁ 𝒴₂ h𝒳 h𝒴 f₁ f₂ h; subst h𝒳; subst h𝒴
    cases eq_of_heq h; exact HEq.refl _
  have hFheq : HEq rν
      (StacksBridge.toAlgebraicStackMap B _ hS hSAlg hAS h𝒳 hA νproj).hom.hom.toFunctor :=
    heqHomToFunctor (StacksBridge.toAlgebraicStack_val B _ hS S hSAlg hAS).symm
      (StacksBridge.toAlgebraicStack_val B _ hS _ h𝒳 hA).symm
      (StacksBridge.toAlgebraicStackMap_hom_heq B (Spec (CommRingCat.of K)) hS
        hSAlg hAS h𝒳 hA νproj).symm
  have hisoFun : rν ≅ eFun ⋙ νfun :=
    transportIso hSval hWval hFheq (compHEq hSval rfl hWval heFun_heq hνfun_heq) hisoAlg
  obtain ⟨αB⟩ := hisoB
  have hαB : eS.hom.functor ⋙ fBfun ≅ rp :=
    transportIso rfl hWval (compHEq rfl rfl hWval (HEq.refl _) hfBfun_heq) (castHEq hWval).symm αB
  have hrν_over : rν ⋙ (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p =
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p :=
    (StacksBridge.toCatFiberedInGroupoidsMap B _ hS νproj).hom.w
  have hrp_over : rp ⋙ (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p =
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p :=
    (StacksBridge.toCatFiberedInGroupoidsMap B _ hS pHom).hom.w
  have heν_over : (eFun ⋙ νfun) ⋙
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p =
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p := by
    rw [Functor.assoc, hνfun_over, heFun_over]
  have heSfB_over : (eS.hom.functor ⋙ fBfun) ⋙
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p =
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p := by
    rw [Functor.assoc, hfBfun_over, eS.hom.w]
  have eFun0_equiv : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor e.hom.hom).IsEquivalence := by
    have hunit : (𝟙 (StacksBridge.toAlgebraicStack B _ hS S hSAlg hAS).val) ≅
        e.hom.hom ≫ e.inv.hom :=
      ⟨e.unit.hom.hom, e.unit.inv.hom,
        congrArg (fun β => β.hom) e.unit.hom_inv_id,
        congrArg (fun β => β.hom) e.unit.inv_hom_id⟩
    have hcounit : e.inv.hom ≫ e.hom.hom ≅ 𝟙 𝒳ν.val :=
      ⟨e.counit.hom.hom, e.counit.inv.hom,
        congrArg (fun β => β.hom) e.counit.hom_inv_id,
        congrArg (fun β => β.hom) e.counit.inv_hom_id⟩
    exact (CategoryTheory.Equivalence.mk _ _
      (Stacks.CategoryTheory.CatFiberedInGroupoids.underlyingIso hunit)
      (Stacks.CategoryTheory.CatFiberedInGroupoids.underlyingIso hcounit)).isEquivalence_functor
  have equivTransport : ∀ {𝒮₁ 𝒮₂ 𝒯₁ 𝒯₂ : BasedCategory.{u, u + 1}
        (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h𝒮 : 𝒮₁ = 𝒮₂) (h𝒯 : 𝒯₁ = 𝒯₂) {F₁ : 𝒮₁.obj ⥤ 𝒯₁.obj} {F₂ : 𝒮₂.obj ⥤ 𝒯₂.obj}
      (hF : HEq F₁ F₂),
      F₂.IsEquivalence → F₁.IsEquivalence := by
    intro 𝒮₁ 𝒮₂ 𝒯₁ 𝒯₂ h𝒮 h𝒯 F₁ F₂ hF h; subst h𝒮; subst h𝒯
    cases eq_of_heq hF; exact h
  haveI : eFun.IsEquivalence := equivTransport hSval rfl heFun_heq eFun0_equiv
  obtain ⟨E_B, _hE_B1, hE_B2⟩ := exists_equivalenceOver_twoFibreProductOver_mapFst
    (StacksBridge.toCatFiberedInGroupoids B _ hS S).property hrν_over heν_over hrp_over hisoFun
  haveI : (Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      νfun rp eFun heFun_over).IsEquivalence :=
    Stacks.CategoryTheory.TwoFibreProductOver.isEquivalence_precomposeFst
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      νfun rp eFun heFun_over
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).property
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).property 𝒳ν.val.property inferInstance hνfun_over
  obtain ⟨E_C, _hE_C⟩ := equivalenceOverOfEquivalence
    (Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      νfun rp eFun heFun_over)
    (Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst_comp_structureFunctor
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      νfun rp eFun heFun_over)
    (Stacks.CategoryTheory.TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _
      (StacksBridge.toCatFiberedInGroupoids B _ hS S).property
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).property
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).property
      heν_over hrp_over)
    (Stacks.CategoryTheory.TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _ 𝒳ν.val.property
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).property
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).property
      hνfun_over hrp_over)
  let E_D := Stacks.CategoryTheory.TwoFibreProductOver.swapEquivalenceOver 𝒳ν.val.val.p
    (StacksBridge.toCatFiberedInGroupoids B _ hS
      ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
    (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p νfun rp
  obtain ⟨E_E, hE_E1, _hE_E2⟩ := exists_equivalenceOver_twoFibreProductOver_mapFst
    (StacksBridge.toCatFiberedInGroupoids B _ hS
      ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).property
    hrp_over heSfB_over hνfun_over hαB.symm
  haveI : eS.hom.functor.IsEquivalence :=
    (CategoryTheory.Equivalence.mk eS.hom.functor eS.inv.functor
      eS.unitIso eS.counitIso).isEquivalence_functor
  haveI : (Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      fBfun νfun eS.hom.functor eS.hom.w).IsEquivalence :=
    Stacks.CategoryTheory.TwoFibreProductOver.isEquivalence_precomposeFst
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      fBfun νfun eS.hom.functor eS.hom.w 𝒳ν.val.property
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).property
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.property inferInstance hfBfun_over
  obtain ⟨E_F, hE_F⟩ := equivalenceOverOfEquivalence
    (Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      fBfun νfun eS.hom.functor eS.hom.w)
    (Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst_comp_structureFunctor
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
      fBfun νfun eS.hom.functor eS.hom.w)
    (Stacks.CategoryTheory.TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _
      (StacksBridge.toCatFiberedInGroupoids B _ hS
        ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).property 𝒳ν.val.property
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).property
      heSfB_over hνfun_over)
    (Stacks.CategoryTheory.TwoFibreProductOver.isFiberedInGroupoids _ _ _ _ _
      (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.property 𝒳ν.val.property
      (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).property
      hfBfun_over hνfun_over)
  let E1 := E_B.trans (E_C.trans (E_D.trans (E_E.trans E_F)))
  have hFfst : Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        fBfun νfun eS.hom.functor eS.hom.w ⋙
      Stacks.CategoryTheory.TwoFibreProductOver.fst
        (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        fBfun νfun =
      Stacks.CategoryTheory.TwoFibreProductOver.fst
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        (eS.hom.functor ⋙ fBfun) νfun ⋙ eS.hom.functor := rfl
  have hDfst : Stacks.CategoryTheory.TwoFibreProductOver.swap 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        νfun rp ⋙
      Stacks.CategoryTheory.TwoFibreProductOver.fst
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        rp νfun =
      Stacks.CategoryTheory.TwoFibreProductOver.snd 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        νfun rp := rfl
  have hCsnd : Stacks.CategoryTheory.TwoFibreProductOver.precomposeFst
        (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        νfun rp eFun heFun_over ⋙
      Stacks.CategoryTheory.TwoFibreProductOver.snd 𝒳ν.val.val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        νfun rp =
      Stacks.CategoryTheory.TwoFibreProductOver.snd
        (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        (eFun ⋙ νfun) rp := rfl
  obtain ⟨iE⟩ := hE_E1
  have compat1 : E1.hom.functor ⋙
        Stacks.CategoryTheory.TwoFibreProductOver.fst
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
          (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
          fBfun νfun ≅
      Stacks.CategoryTheory.TwoFibreProductOver.snd
        (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
        (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
        rν rp ⋙ eS.hom.functor := by
    calc E1.hom.functor ⋙
          Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
            fBfun νfun
        = E_B.hom.functor ⋙ E_C.hom.functor ⋙ E_D.hom.functor ⋙ E_E.hom.functor ⋙
            (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (StacksBridge.toCatFiberedInGroupoids B _ hS
                ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p 𝒳ν.val.val.p
              (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
              (eS.hom.functor ⋙ fBfun) νfun ⋙ eS.hom.functor) := by
          rw [show E1.hom.functor = E_B.hom.functor ⋙ E_C.hom.functor ⋙ E_D.hom.functor ⋙
              E_E.hom.functor ⋙ E_F.hom.functor from rfl]
          simp only [Functor.assoc, hE_F, hFfst]
      _ ≅ E_B.hom.functor ⋙ E_C.hom.functor ⋙ E_D.hom.functor ⋙
            (Stacks.CategoryTheory.TwoFibreProductOver.fst
              (StacksBridge.toCatFiberedInGroupoids B _ hS
                ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p 𝒳ν.val.val.p
              (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
              rp νfun ⋙ eS.hom.functor) :=
          Functor.isoWhiskerLeft (E_B.hom.functor ⋙ E_C.hom.functor ⋙ E_D.hom.functor) (Functor.isoWhiskerRight iE eS.hom.functor)
      _ = E_B.hom.functor ⋙ E_C.hom.functor ⋙
            (Stacks.CategoryTheory.TwoFibreProductOver.snd 𝒳ν.val.val.p
              (StacksBridge.toCatFiberedInGroupoids B _ hS
                ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
              (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
              νfun rp ⋙ eS.hom.functor) :=
          congrArg (fun F => E_B.hom.functor ⋙ E_C.hom.functor ⋙ F ⋙ eS.hom.functor) hDfst
      _ = Stacks.CategoryTheory.TwoFibreProductOver.snd
            (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
            rν rp ⋙ eS.hom.functor := by
          calc E_B.hom.functor ⋙ E_C.hom.functor ⋙
                (Stacks.CategoryTheory.TwoFibreProductOver.snd 𝒳ν.val.val.p
                  (StacksBridge.toCatFiberedInGroupoids B _ hS
                    ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
                  (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
                  νfun rp ⋙ eS.hom.functor)
              = E_B.hom.functor ⋙
                  (Stacks.CategoryTheory.TwoFibreProductOver.snd
                    (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
                    (StacksBridge.toCatFiberedInGroupoids B _ hS
                      ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
                    (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
                    (eFun ⋙ νfun) rp ⋙ eS.hom.functor) :=
                by rw [_hE_C]; exact congrArg (fun F => E_B.hom.functor ⋙ F ⋙ eS.hom.functor) hCsnd
            _ = Stacks.CategoryTheory.TwoFibreProductOver.snd
                  (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
                  (StacksBridge.toCatFiberedInGroupoids B _ hS
                    ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
                  (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
                  rν rp ⋙ eS.hom.functor :=
                congrArg (· ⋙ eS.hom.functor) hE_B2
  obtain ⟨k0, _hk0fst, hk0snd, hk0equiv⟩ :=
    StacksBridge.exists_twoFibreProductComparison B (Spec (CommRingCat.of K)) hS νproj pHom
  haveI : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0).IsEquivalence := hk0equiv
  obtain ⟨E0, hE0hom⟩ := equivalenceOverOfEquivalence (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0)
    k0.hom.w
    (StacksBridge.toCatFiberedInGroupoids B _ hS
      (StackOver.twoFibreProduct νproj pHom)).property
    (Stacks.CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare.{u, u, u + 1, u + 1}
      (StacksBridge.toCatFiberedInGroupoidsMap B _ hS νproj)
      (StacksBridge.toCatFiberedInGroupoidsMap B _ hS pHom)).pt.property
  obtain ⟨hk0snd_iso⟩ := hk0snd
  have hk0fun_snd : Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0 ⋙
        Stacks.CategoryTheory.TwoFibreProductOver.snd
          (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
          (StacksBridge.toCatFiberedInGroupoids B _ hS
            ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
          (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
          rν rp ≅
      Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
        (StacksBridge.toCatFiberedInGroupoidsMap B _ hS (StackOver.twoFibreProductSnd νproj pHom)) :=
    (Stacks.CategoryTheory.CatFiberedInGroupoids.underlyingIso hk0snd_iso).symm
  have compat_restr : Nonempty ((E0.trans E1).hom.functor ⋙
        Stacks.CategoryTheory.TwoFibreProductOver.fst
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
          (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
          fBfun νfun ≅
      Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
            (StackOver.twoFibreProductSnd νproj pHom)) ⋙
        eS.hom.functor) := by
    have htrans : (E0.trans E1).hom.functor =
        Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0 ⋙ E1.hom.functor := by
      rw [show (E0.trans E1).hom.functor = E0.hom.functor ⋙ E1.hom.functor from rfl, hE0hom]
    have stepA : (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0 ⋙ E1.hom.functor) ⋙
          Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
            fBfun νfun ≅
        Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0 ⋙
          Stacks.CategoryTheory.TwoFibreProductOver.snd
            (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
            rν rp ⋙ eS.hom.functor := by
      exact Functor.isoWhiskerLeft (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0) compat1
    have stepB : Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor k0 ⋙
          Stacks.CategoryTheory.TwoFibreProductOver.snd
            (StacksBridge.toCatFiberedInGroupoids B _ hS S).val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS
              ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩).val.p
            (StacksBridge.toCatFiberedInGroupoids B _ hS (W.W.toStackOver X)).val.p
            rν rp ⋙ eS.hom.functor ≅
        Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
          (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
            (StackOver.twoFibreProductSnd νproj pHom)) ⋙ eS.hom.functor :=
      Functor.isoWhiskerRight hk0fun_snd eS.hom.functor
    rw [htrans]
    exact ⟨stepA ≪≫ stepB⟩
  have transportTarget : ∀ {𝒵 : BasedCategory.{u, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)}
      (h𝒵 : 𝒵 = (StacksBridge.toAlgebraicStack.{u, u} B _ hS (W.W.toStackOver X) h𝒳 hA).val.val)
      {Ff : (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
          (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.obj ⥤ 𝒵.obj}
      {Fν : 𝒳ν.val.val.obj ⥤ 𝒵.obj}
      (hFf : HEq Ff (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom))
      (hFν : HEq Fν (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor ν.hom))
      (E : Stacks.StacksRepresentableCFG.EquivalenceOver
        (StacksBridge.toCatFiberedInGroupoids B _ hS
          (StackOver.twoFibreProduct νproj pHom)).val.p
        (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p 𝒵.p Ff Fν))
      (hc : Nonempty (E.hom.functor ⋙
        Stacks.CategoryTheory.TwoFibreProductOver.fst
          (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
            (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p 𝒵.p Ff Fν ≅
        Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
            (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
              (StackOver.twoFibreProductSnd νproj pHom)) ⋙
          eS.hom.functor)),
      ∃ E' : Stacks.StacksRepresentableCFG.EquivalenceOver
          (StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p
          (Stacks.CategoryTheory.TwoFibreProductOver.structureFunctor
            (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
            (StacksBridge.toAlgebraicStack.{u, u} B _ hS (W.W.toStackOver X) h𝒳 hA).val.val.p
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom)
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor ν.hom)),
        Nonempty (E'.hom.functor ⋙
          Stacks.CategoryTheory.TwoFibreProductOver.fst
            (Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
              (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)).val.val.p 𝒳ν.val.val.p
            (StacksBridge.toAlgebraicStack.{u, u} B _ hS (W.W.toStackOver X) h𝒳 hA).val.val.p
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor fB.hom)
            (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor ν.hom) ≅
          Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor
              (StacksBridge.toCatFiberedInGroupoidsMap B _ hS
                (StackOver.twoFibreProductSnd νproj pHom)) ⋙
            eS.hom.functor) := by
    intro 𝒵 h𝒵 Ff Fν hFf hFν E hc; subst h𝒵
    cases eq_of_heq hFf; cases eq_of_heq hFν; exact ⟨E, hc⟩
  obtain ⟨E_final, hcompat_final⟩ :=
    transportTarget hWval hfBfun_heq hνfun_heq (E0.trans E1) compat_restr
  exact ⟨E_final, hcompat_final⟩

end HodgeAtoms.Stack.IntegralSubstack
