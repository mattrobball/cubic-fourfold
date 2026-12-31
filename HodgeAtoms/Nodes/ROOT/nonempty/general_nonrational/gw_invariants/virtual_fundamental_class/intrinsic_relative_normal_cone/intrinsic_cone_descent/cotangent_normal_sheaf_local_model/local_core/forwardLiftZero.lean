module
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardScalarSource.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroImage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardZeroOver
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section
open CategoryTheory Bicategory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (ι map)
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {Z : StackInGroupoids.{0}}
    {π : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {pX : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}

open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans
variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z π pX)
    (B : PointedContractingA1Action Y W ρ pY)
    (q : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P)
    (n : Z.toSchPseudofunctor.CoGrothendieck ⥤ P.CoGrothendieck) [n.Full] [n.Faithful]
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ D) [E.Faithful]
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    (hn : n ⋙ Pseudofunctor.CoGrothendieck.forget P = map π ⋙ E)
    (R : D ⥤ P.CoGrothendieck)
    (c₀ : ∀ z : Z.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj z
      letI := L.monoidal y.base
      n.obj ⟨z.base, (A.zeroSection.app ⟨op z.base⟩).toFunctor.obj
        ((π.app ⟨op z.base⟩).toFunctor.obj z.fiber)⟩ ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)
    (d₀ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
      let y := n.obj ((map q).obj w)
      letI := L.monoidal y.base
      n.obj ((map q).obj ⟨w.base, (B.zeroSection.app ⟨op w.base⟩).toFunctor.obj
        ((ρ.app ⟨op w.base⟩).toFunctor.obj w.fiber)⟩) ≅ ⟨y.base, 𝟙_ (P.obj ⟨op y.base⟩)⟩)

set_option backward.isDefEq.respectTransparency false in
theorem chartForwardLiftZeroCell
    (hz : ∀ z, (c₀ z).hom.base ≫ (eqToIso hn).hom.app z =
      (eqToIso hn).hom.app ((map A.zeroSection).obj ((map π).obj z)) ≫
        E.map ((ι X.toSchPseudofunctor z.base).map
          (onTest(A.zeroSection_over,z.base) ((map π).obj z).fiber)))
    (ζ : map A.zeroSection ⋙ n ≅ E ⋙ R)
    (hζ : ∀ z, HEq (c₀ z).hom (ζ.hom.app ((map π).obj z) ≫ R.map ((eqToIso hn).inv.app z)))
    (hd₀ : ∀ w, (d₀ w).hom.base ≫ ((chartForwardBaseIso q n E u o hn) w).hom =
        ((chartForwardBaseIso q n E u o hn) ((map B.zeroSection).obj ((map ρ).obj w))).hom ≫
          E.map ((ι X.toSchPseudofunctor w.base).map
            (atTest(u,w.base).map (onTest(B.zeroSection_over,w.base) ((map ρ).obj w).fiber))))
    (δ : map B.zeroSection ⋙ map q ⋙ n ≅ map u ⋙ E ⋙ R)
    (hδ : ∀ w, HEq (d₀ w).hom (δ.hom.app ((map ρ).obj w) ≫ R.map ((chartForwardBaseIso q n E u o hn) w).inv))
    (hR : ∀ y : D, letI := L.monoidal y; R.obj y = (⟨y, 𝟙_ (P.obj ⟨op y⟩)⟩ : P.CoGrothendieck)) :
    ∃ z : B.zeroSection ≫ q ≅ u ≫ A.zeroSection,
      (∀ (T : Scheme.{0}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
        atTest(π,T).map (onTest(z,T) y) ≫ onTest(A.zeroSection_over,T) (atTest(u,T).obj y) =
          onTest(o,T) (atTest(B.zeroSection,T).obj y) ≫
            atTest(u,T).map (onTest(B.zeroSection_over,T) y)) ∧
      ∀ (T : Scheme.{0}) (x : W.toSchPseudofunctor.obj ⟨op T⟩),
        n.map ((ι Z.toSchPseudofunctor T).map (onTest(z,T) (atTest(ρ,T).obj x))) =
          (d₀ ⟨T,x⟩).hom ≫ (c₀ ((map q).obj ⟨T,x⟩)).inv ≫
            n.map ((ι Z.toSchPseudofunctor T).map
              (atTest(A.zeroSection,T).map (onTest(o,T) x))) := by
  have hcomp : ∀ {X₁ Y₁ : StackInGroupoids.{0}}
      {α β : X₁.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor} (σ : α ≅ β)
      (T : Scheme.{0}) (x : X₁.toSchPseudofunctor.obj ⟨op T⟩),
      onTest(σ, T) x ≫ onTest(σ.symm, T) x = 𝟙 _ ∧
        onTest(σ.symm, T) x ≫ onTest(σ, T) x = 𝟙 _ := by
    intro X₁ Y₁ α β σ T x
    constructor
    · have h := Iso.hom_inv_id
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨op T⟩)).app x)
      simp only [Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] at h
      exact h
    · have h := Iso.inv_hom_id
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp σ ⟨op T⟩)).app x)
      simp only [Iso.app_hom, Iso.app_inv, Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv,
        Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_inv] at h
      exact h
  have hmodinv : ∀ {X₁ Y₁ : StackInGroupoids.{0}}
      {α β : X₁.toSchPseudofunctor ⟶ Y₁.toSchPseudofunctor} (σ : α ≅ β)
      (e : X₁.toSchPseudofunctor.CoGrothendieck),
      (totalModificationComponent σ e).inv =
        (ι Y₁.toSchPseudofunctor e.base).map (onTest(σ.symm, e.base) e.fiber) := by
    intro X₁ Y₁ α β σ e
    simp only [totalModificationComponent, Functor.mapIso_inv, Iso.app_inv, Cat.Hom.toNatIso_inv,
      Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom]
  obtain ⟨e, he⟩ : ∃ e : map (B.zeroSection ≫ q) ⋙ n ≅ map (u ≫ A.zeroSection) ⋙ n,
      ∀ x, e.hom.app x =
        n.map ((Pseudofunctor.CoGrothendieck.mapCompIso B.zeroSection q).hom.app x) ≫
          δ.hom.app x ≫ ζ.inv.app ((map u).obj x) ≫
          n.map ((Pseudofunctor.CoGrothendieck.mapCompIso u A.zeroSection).inv.app x) :=
    ⟨Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso B.zeroSection q) n ≪≫ δ ≪≫
      Functor.isoWhiskerLeft (map u) ζ.symm ≪≫
      Functor.isoWhiskerRight (Pseudofunctor.CoGrothendieck.mapCompIso u A.zeroSection).symm n,
      fun x => by
        simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
          Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
          Iso.symm_hom]⟩
  have hstep2 : ∀ w, e.hom.app ((map ρ).obj w) =
      (d₀ w).hom ≫ (c₀ ((map q).obj w)).inv ≫
        n.map ((ι Z.toSchPseudofunctor w.base).map
          (atTest(A.zeroSection, w.base).map (onTest(o, w.base) w.fiber))) :=
    chartZeroLiftImage A B q L n E u o hn R c₀ d₀ ζ hζ δ hδ hR e he
  have he_at : ∀ w, (Pseudofunctor.CoGrothendieck.forget P).map (e.hom.app ((map ρ).obj w)) =
      eqToHom (Functor.congr_obj hn ((map (B.zeroSection ≫ q)).obj ((map ρ).obj w))) ≫
        E.map ((ι X.toSchPseudofunctor w.base).map
          (onTest(o, w.base) (atTest(B.zeroSection, w.base).obj ((map ρ).obj w).fiber) ≫
            atTest(u, w.base).map (onTest(B.zeroSection_over, w.base) ((map ρ).obj w).fiber) ≫
            onTest(A.zeroSection_over.symm, w.base)
              (atTest(u, w.base).obj ((map ρ).obj w).fiber))) ≫
        eqToHom (Functor.congr_obj hn ((map (u ≫ A.zeroSection)).obj ((map ρ).obj w))).symm := chartZeroImageOver A B q L n E u o hn c₀ d₀ hz hd₀ e hstep2
  have proj_at : ∀ w, (map π).map (n.preimage (e.hom.app ((map ρ).obj w))) =
      (ι X.toSchPseudofunctor w.base).map
        (onTest(o, w.base) (atTest(B.zeroSection, w.base).obj ((map ρ).obj w).fiber) ≫
          atTest(u, w.base).map (onTest(B.zeroSection_over, w.base) ((map ρ).obj w).fiber) ≫
          onTest(A.zeroSection_over.symm, w.base)
            (atTest(u, w.base).obj ((map ρ).obj w).fiber)) := by
    intro w
    apply E.map_injective
    have eq := Functor.congr_hom hn (n.preimage (e.hom.app ((map ρ).obj w)))
    rw [Functor.comp_map, n.map_preimage, he_at w, Functor.comp_map] at eq
    exact (cancel_mono _).mp ((cancel_epi _).mp eq.symm)
  have proj : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
      (map π).map (n.preimage (e.hom.app x)) =
        (ι X.toSchPseudofunctor x.base).map
          (onTest(o, x.base) (atTest(B.zeroSection, x.base).obj x.fiber) ≫
            atTest(u, x.base).map (onTest(B.zeroSection_over, x.base) x.fiber) ≫
            onTest(A.zeroSection_over.symm, x.base) (atTest(u, x.base).obj x.fiber)) := by
    intro x
    obtain ⟨T, y⟩ := x
    have hnatΦ : (ι X.toSchPseudofunctor T).map
        (atTest(π, T).map (atTest(q, T).map
          (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)))) ≫
        (map π).map (n.preimage (e.hom.app ⟨T, y⟩)) =
        (map π).map (n.preimage
          (e.hom.app ⟨T, atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y)⟩)) ≫
        (ι X.toSchPseudofunctor T).map
          (atTest(π, T).map (atTest(A.zeroSection, T).map
            (atTest(u, T).map (onTest(B.zeroSection_over, T) y)))) := by
      have hnat := e.hom.naturality ((ι Y.toSchPseudofunctor T).map (onTest(B.zeroSection_over, T) y))
      have hpre : (ι Z.toSchPseudofunctor T).map
          (atTest(q, T).map (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
          n.preimage (e.hom.app ⟨T, y⟩) =
          n.preimage (e.hom.app ⟨T, atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y)⟩) ≫
          (ι Z.toSchPseudofunctor T).map
            (atTest(A.zeroSection, T).map
              (atTest(u, T).map (onTest(B.zeroSection_over, T) y))) := by
        apply n.map_injective
        rw [n.map_comp, n.map_comp, n.map_preimage, n.map_preimage]
        simp only [Functor.comp_map,
          Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι] at hnat
        exact hnat
      have hcon := congrArg (map π).map hpre
      simpa only [Functor.map_comp,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι] using hcon
    have hδnat : atTest(π, T).map (atTest(q, T).map
        (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
        (onTest(o, T) (atTest(B.zeroSection, T).obj y) ≫
          atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
          onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y)) =
        (onTest(o, T) (atTest(B.zeroSection, T).obj
            (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
          atTest(u, T).map (onTest(B.zeroSection_over, T)
            (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
          onTest(A.zeroSection_over.symm, T)
            (atTest(u, T).obj (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y)))) ≫
        atTest(π, T).map (atTest(A.zeroSection, T).map
          (atTest(u, T).map (onTest(B.zeroSection_over, T) y))) := by
      have hOnat : atTest(π, T).map (atTest(q, T).map
          (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
          onTest(o, T) (atTest(B.zeroSection, T).obj y) =
          onTest(o, T) (atTest(B.zeroSection, T).obj
            (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
          atTest(u, T).map (atTest(ρ, T).map
            (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) :=
        (o.hom.as.app ⟨op T⟩).toNatTrans.naturality _
      have hBnat : atTest(ρ, T).map
          (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)) ≫
          onTest(B.zeroSection_over, T) y =
          onTest(B.zeroSection_over, T)
            (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y)) ≫
          onTest(B.zeroSection_over, T) y :=
        (B.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.naturality _
      have hAnat : atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
          onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y) =
          onTest(A.zeroSection_over.symm, T)
            (atTest(u, T).obj (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
          atTest(π, T).map (atTest(A.zeroSection, T).map
            (atTest(u, T).map (onTest(B.zeroSection_over, T) y))) :=
        (A.zeroSection_over.symm.hom.as.app ⟨op T⟩).toNatTrans.naturality _
      have hmid : atTest(u, T).map (atTest(ρ, T).map
            (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
          atTest(u, T).map (onTest(B.zeroSection_over, T) y) =
          atTest(u, T).map (onTest(B.zeroSection_over, T)
            (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
          atTest(u, T).map (onTest(B.zeroSection_over, T) y) := by
        rw [← CategoryTheory.Functor.map_comp, hBnat, CategoryTheory.Functor.map_comp]
      calc atTest(π, T).map (atTest(q, T).map
              (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
            (onTest(o, T) (atTest(B.zeroSection, T).obj y) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
              onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y))
          = (atTest(π, T).map (atTest(q, T).map
                (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
              onTest(o, T) (atTest(B.zeroSection, T).obj y)) ≫
            atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
            onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y) := by
            rw [Category.assoc]
        _ = onTest(o, T) (atTest(B.zeroSection, T).obj
                (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              atTest(u, T).map (atTest(ρ, T).map
                (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
              onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y) := by
            rw [hOnat, Category.assoc]
        _ = onTest(o, T) (atTest(B.zeroSection, T).obj
                (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              (atTest(u, T).map (atTest(ρ, T).map
                  (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y))) ≫
                atTest(u, T).map (onTest(B.zeroSection_over, T) y)) ≫
              onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y) := by
            rw [Category.assoc]
        _ = onTest(o, T) (atTest(B.zeroSection, T).obj
                (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              (atTest(u, T).map (onTest(B.zeroSection_over, T)
                  (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
                atTest(u, T).map (onTest(B.zeroSection_over, T) y)) ≫
              onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y) := by
            rw [hmid]
        _ = onTest(o, T) (atTest(B.zeroSection, T).obj
                (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T)
                  (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
              onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y) := by
            rw [Category.assoc]
        _ = onTest(o, T) (atTest(B.zeroSection, T).obj
                (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T)
                  (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              (onTest(A.zeroSection_over.symm, T)
                  (atTest(u, T).obj (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
                atTest(π, T).map (atTest(A.zeroSection, T).map
                  (atTest(u, T).map (onTest(B.zeroSection_over, T) y)))) := by
            rw [hAnat]
        _ = (onTest(o, T) (atTest(B.zeroSection, T).obj
                (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T)
                (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
              onTest(A.zeroSection_over.symm, T)
                (atTest(u, T).obj (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y)))) ≫
            atTest(π, T).map (atTest(A.zeroSection, T).map
              (atTest(u, T).map (onTest(B.zeroSection_over, T) y))) := by
            rw [Category.assoc, Category.assoc]
    have hprojρ : (map π).map (n.preimage
        (e.hom.app ⟨T, atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y)⟩)) =
        (ι X.toSchPseudofunctor T).map
          (onTest(o, T) (atTest(B.zeroSection, T).obj
              (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
            atTest(u, T).map (onTest(B.zeroSection_over, T)
              (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y))) ≫
            onTest(A.zeroSection_over.symm, T)
              (atTest(u, T).obj (atTest(ρ, T).obj (atTest(B.zeroSection, T).obj y)))) :=
      proj_at ⟨T, atTest(B.zeroSection, T).obj y⟩
    have hAinv : (ι X.toSchPseudofunctor T).map
        (atTest(π, T).map (atTest(q, T).map
          (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)))) ≫
        (ι X.toSchPseudofunctor T).map
          (atTest(π, T).map (atTest(q, T).map
            (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over.symm, T) y)))) = 𝟙 _ ∧
        (ι X.toSchPseudofunctor T).map
          (atTest(π, T).map (atTest(q, T).map
            (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over.symm, T) y)))) ≫
        (ι X.toSchPseudofunctor T).map
          (atTest(π, T).map (atTest(q, T).map
            (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)))) = 𝟙 _ := by
      constructor
      · simp only [← CategoryTheory.Functor.map_comp,
          (hcomp B.zeroSection_over T y).1, CategoryTheory.Functor.map_id]
      · simp only [← CategoryTheory.Functor.map_comp,
          (hcomp B.zeroSection_over T y).2, CategoryTheory.Functor.map_id]
    have hcomb : (ι X.toSchPseudofunctor T).map
        (atTest(π, T).map (atTest(q, T).map
          (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)))) ≫
        (map π).map (n.preimage (e.hom.app ⟨T, y⟩)) =
        (ι X.toSchPseudofunctor T).map
          (atTest(π, T).map (atTest(q, T).map
            (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)))) ≫
        (ι X.toSchPseudofunctor T).map
          (onTest(o, T) (atTest(B.zeroSection, T).obj y) ≫
            atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
            onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y)) := by
      rw [hnatΦ, hprojρ, ← CategoryTheory.Functor.map_comp, ← hδnat,
        CategoryTheory.Functor.map_comp]
    calc (map π).map (n.preimage (e.hom.app ⟨T, y⟩))
        = (ι X.toSchPseudofunctor T).map
            (atTest(π, T).map (atTest(q, T).map
              (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over.symm, T) y)))) ≫
          (ι X.toSchPseudofunctor T).map
            (atTest(π, T).map (atTest(q, T).map
              (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)))) ≫
          (map π).map (n.preimage (e.hom.app ⟨T, y⟩)) := by
          rw [← Category.assoc, hAinv.2, Category.id_comp]
      _ = (ι X.toSchPseudofunctor T).map
            (atTest(π, T).map (atTest(q, T).map
              (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over.symm, T) y)))) ≫
          (ι X.toSchPseudofunctor T).map
            (atTest(π, T).map (atTest(q, T).map
              (atTest(B.zeroSection, T).map (onTest(B.zeroSection_over, T) y)))) ≫
          (ι X.toSchPseudofunctor T).map
            (onTest(o, T) (atTest(B.zeroSection, T).obj y) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
              onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y)) := by
          rw [hcomb]
      _ = (ι X.toSchPseudofunctor T).map
            (onTest(o, T) (atTest(B.zeroSection, T).obj y) ≫
              atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
              onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y)) := by
          rw [← Category.assoc, hAinv.2, Category.id_comp]
  have hv : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
      (n.preimage (e.hom.app x)).base = 𝟙 x.base :=
    fun x => congrArg (fun k => k.base) (proj x)
  obtain ⟨zcell, hzcell⟩ := chartForwardIso_preimage n e hv
  have ha : ∀ (T : Scheme.{0}) (y : Y.toSchPseudofunctor.obj ⟨op T⟩),
      (ι Z.toSchPseudofunctor T).map (onTest(zcell, T) y) =
        n.preimage (e.hom.app ⟨T, y⟩) := by
    intro T y
    have hb : (n.preimage (e.hom.app ⟨T, y⟩)).base = 𝟙 T := hv ⟨T, y⟩
    rw [hzcell ⟨op T⟩ y]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb.symm ?_
    rw [Pseudofunctor.CoGrothendieck.ι_map_fiber, Category.assoc, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  refine ⟨zcell, ?_, ?_⟩
  · intro T y
    have hπz : atTest(π, T).map (onTest(zcell, T) y) =
        onTest(o, T) (atTest(B.zeroSection, T).obj y) ≫
          atTest(u, T).map (onTest(B.zeroSection_over, T) y) ≫
          onTest(A.zeroSection_over.symm, T) (atTest(u, T).obj y) := by
      haveI : (ι X.toSchPseudofunctor T).Faithful :=
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
          (F := X.toSchPseudofunctor) T
      apply (ι X.toSchPseudofunctor T).map_injective
      rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, ha T y]
      exact proj ⟨T, y⟩
    rw [hπz]
    simp only [Category.assoc, (hcomp A.zeroSection_over T (atTest(u, T).obj y)).2]
    erw [Category.comp_id]
  · intro T x
    rw [ha T (atTest(ρ, T).obj x), n.map_preimage]
    exact hstep2 ⟨T, x⟩

end HodgeAtoms.Stack.CotangentLocal
