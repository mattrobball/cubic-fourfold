module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

universe v u v' u'

/-- Propagating the trace-duality bijection from an object `X` to its tensor `X ⊗ L B`, for
an object `B` whose projection morphism `R X ⊗ B ⟶ R (X ⊗ L B)` is invertible. -/
@[blueprint "HodgeAtoms.Stack.bijective_comp_traceDuality_iso_twist"]
theorem bijective_comp_traceDuality_iso_twist
    {A : Type u} [Category.{v} A] [MonoidalCategory.{v} A] [SymmetricCategory.{v} A]
    [MonoidalClosed.{v} A]
    {B : Type u'} [Category.{v'} B] [MonoidalCategory.{v'} B] [SymmetricCategory.{v'} B]
    [MonoidalClosed.{v'} B]
    (L : B ⥤ A) (R : A ⥤ B) (adj : L ⊣ R) [L.Braided]
    {X H E : A} [ExactPairing E X] {U : B}
    (tr : R.obj H ⟶ U)
    (hδ : IsIso (HodgeAtoms.traceDualityMorphism adj (traceEvalPair X H) tr))
    (B₀ : B)
    (hπ : IsIso (adj.homEquiv (R.obj X ⊗ B₀) (X ⊗ L.obj B₀)
      ((Functor.Monoidal.μIso L (R.obj X) B₀).inv ≫
        (adj.counit.app X ⊗ₘ 𝟙 (L.obj B₀))))) :
    Function.Bijective (fun g : X ⊗ L.obj B₀ ⟶ H => R.map g ≫ tr) := by
  letI : ExactPairing ((ihom X).obj (𝟙_ A)) X := TauCeti.exactPairingIhomUnit E X
  let D : A := (ihom X).obj (𝟙_ A)
  let q : L.obj (R.obj X ⊗ B₀) ⟶ X ⊗ L.obj B₀ :=
    (Functor.Monoidal.μIso L (R.obj X) B₀).inv ≫ (adj.counit.app X ⊗ₘ 𝟙 (L.obj B₀))
  let π : R.obj X ⊗ B₀ ⟶ R.obj (X ⊗ L.obj B₀) :=
    adj.homEquiv (R.obj X ⊗ B₀) (X ⊗ L.obj B₀) q
  haveI hπ' : IsIso π := by simpa only [π, q] using hπ
  let πi : (R.obj X ⊗ B₀) ≅ R.obj (X ⊗ L.obj B₀) := asIso π
  let e1 : (X ⊗ L.obj B₀ ⟶ H) ≃ (L.obj B₀ ⟶ D ⊗ H) :=
    { toFun := fun g =>
        (ihom.adjunction X).homEquiv (L.obj B₀) H g ≫
          (TauCeti.ihomIsoTensorLeft D X).hom.app H
      invFun := fun d =>
        ((ihom.adjunction X).homEquiv (L.obj B₀) H).symm
          (d ≫ (TauCeti.ihomIsoTensorLeft D X).inv.app H)
      left_inv := by
        intro g
        dsimp only
        simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id,
          Equiv.symm_apply_apply]
      right_inv := by
        intro d
        dsimp only
        rw [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app]
        exact Category.comp_id d }
  let e2 : (L.obj B₀ ⟶ D ⊗ H) ≃ (B₀ ⟶ R.obj (D ⊗ H)) :=
    { toFun := fun c => adj.homEquiv B₀ (D ⊗ H) c
      invFun := fun s => (adj.homEquiv B₀ (D ⊗ H)).symm s
      left_inv := fun c => by simp only [Equiv.symm_apply_apply]
      right_inv := fun s => by simp only [Equiv.apply_symm_apply] }
  haveI := hδ
  let δi : R.obj (D ⊗ H) ≅ (ihom (R.obj X)).obj U :=
    asIso (HodgeAtoms.traceDualityMorphism adj (traceEvalPair X H) tr)
  let e3 : (B₀ ⟶ R.obj (D ⊗ H)) ≃ (B₀ ⟶ (ihom (R.obj X)).obj U) :=
    { toFun := fun s => s ≫ δi.hom
      invFun := fun s => s ≫ δi.inv
      left_inv := by
        intro s
        dsimp only
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv := by
        intro s
        dsimp only
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let e4 : (B₀ ⟶ (ihom (R.obj X)).obj U) ≃ (R.obj X ⊗ B₀ ⟶ U) :=
    ((ihom.adjunction (R.obj X)).homEquiv B₀ U).symm
  let e5 : (R.obj X ⊗ B₀ ⟶ U) ≃ (R.obj (X ⊗ L.obj B₀) ⟶ U) :=
    { toFun := fun t => πi.inv ≫ t
      invFun := fun s => πi.hom ≫ s
      left_inv := by
        intro t
        dsimp only
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      right_inv := by
        intro s
        dsimp only
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] }
  have hcomp : ∀ g : X ⊗ L.obj B₀ ⟶ H,
      e5 (e4 (e3 (e2 (e1 g)))) = R.map g ≫ tr := by
    intro g
    letI : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
    let u : L.obj B₀ ⟶ (ihom X).obj H :=
      (ihom.adjunction X).homEquiv (L.obj B₀) H g
    let c : L.obj B₀ ⟶ D ⊗ H :=
      u ≫ (TauCeti.ihomIsoTensorLeft D X).hom.app H
    let h : B₀ ⟶ R.obj (D ⊗ H) := adj.homEquiv B₀ (D ⊗ H) c
    let s : B₀ ⟶ (ihom (R.obj X)).obj U := h ≫ δi.hom
    have hval : e4 (e3 (e2 (e1 g))) =
        ((ihom.adjunction (R.obj X)).homEquiv B₀ U).symm s := by rfl
    have hun : ∀ (Y : B) (z : Y ⟶ (ihom (R.obj X)).obj U),
        ((ihom.adjunction (R.obj X)).homEquiv Y U).symm z =
          (R.obj X ◁ z) ≫ (ihom.ev (R.obj X)).app U := fun Y z =>
      MonoidalClosed.uncurry_eq z
    have hδun : (R.obj X ◁ δi.hom) ≫ (ihom.ev (R.obj X)).app U =
        (β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
          Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H) ≫ tr := by
      have hh := HodgeAtoms.traceDualityMorphism_uncurry adj (traceEvalPair X H) tr
      rw [hun (R.obj (D ⊗ H))] at hh
      exact hh
    have hstep : (R.obj X ◁ h) ≫ (β_ (R.obj X) (R.obj (D ⊗ H))).hom =
        (β_ (R.obj X) B₀).hom ≫ (h ▷ R.obj X) :=
      BraidedCategory.braiding_naturality_right (R.obj X) h
    have hdb : ((TauCeti.ihomIsoTensorLeft D X).hom.app H ▷ X) ≫ traceEvalPair X H =
        (β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H := by
      have hb : ((TauCeti.ihomIsoTensorLeft D X).hom.app H ▷ X) ≫
          (β_ (((ihom X).obj (𝟙_ A)) ⊗ H) X).hom =
          (β_ ((ihom X).obj H) X).hom ≫
            (X ◁ (TauCeti.ihomIsoTensorLeft D X).hom.app H) :=
        BraidedCategory.braiding_naturality_left _ _
      calc
        ((TauCeti.ihomIsoTensorLeft D X).hom.app H ▷ X) ≫ traceEvalPair X H
          = (((TauCeti.ihomIsoTensorLeft D X).hom.app H ▷ X) ≫
              (β_ (((ihom X).obj (𝟙_ A)) ⊗ H) X).hom) ≫
              (α_ X (((ihom X).obj (𝟙_ A))) H).inv ≫
                (((ihom.ev X).app (𝟙_ A)) ▷ H) ≫ (λ_ H).hom := by
              rw [traceEvalPair_eq]
              simp only [Category.assoc]
        _ = ((β_ ((ihom X).obj H) X).hom ≫
              (X ◁ (TauCeti.ihomIsoTensorLeft D X).hom.app H)) ≫
              (α_ X (((ihom X).obj (𝟙_ A))) H).inv ≫
                (((ihom.ev X).app (𝟙_ A)) ▷ H) ≫ (λ_ H).hom := by rw [hb]
        _ = (β_ ((ihom X).obj H) X).hom ≫
              ((X ◁ (TauCeti.ihomIsoTensorLeft D X).hom.app H) ≫
              (α_ X (((ihom X).obj (𝟙_ A))) H).inv ≫
                (((ihom.ev X).app (𝟙_ A)) ▷ H) ≫ (λ_ H).hom) := by
              simp only [Category.assoc]
        _ = (β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H := by
              rw [← TauCeti.exactPairingIhomUnit_evaluation (D := E) (Y := X)]
              rw [TauCeti.whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation]
    have huncurry : (X ◁ u) ≫ (ihom.ev X).app H = g := by
      rw [← MonoidalClosed.uncurry_eq u]
      exact MonoidalClosed.uncurry_curry g
    have h3 : (c ▷ X) ≫ traceEvalPair X H =
        (β_ (L.obj B₀) X).hom ≫ g := by
      have hb : (u ▷ X) ≫ (β_ ((ihom X).obj H) X).hom =
          (β_ (L.obj B₀) X).hom ≫ (X ◁ u) :=
        BraidedCategory.braiding_naturality_left u X
      calc
        (c ▷ X) ≫ traceEvalPair X H
          = ((u ▷ X) ≫
              ((TauCeti.ihomIsoTensorLeft D X).hom.app H ▷ X)) ≫
              traceEvalPair X H := by
              simp only [c, comp_whiskerRight]
        _ = (u ▷ X) ≫
              (((TauCeti.ihomIsoTensorLeft D X).hom.app H ▷ X) ≫
                traceEvalPair X H) := by
              rw [Category.assoc]
        _ = (u ▷ X) ≫
              ((β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H) := by rw [hdb]
        _ = ((u ▷ X) ≫ (β_ ((ihom X).obj H) X).hom) ≫ (ihom.ev X).app H := by
              rw [Category.assoc]
        _ = ((β_ (L.obj B₀) X).hom ≫ (X ◁ u)) ≫ (ihom.ev X).app H := by rw [hb]
        _ = (β_ (L.obj B₀) X).hom ≫ ((X ◁ u) ≫ (ihom.ev X).app H) := by
              rw [Category.assoc]
        _ = (β_ (L.obj B₀) X).hom ≫ g := by rw [huncurry]
    let C1 : R.obj X ⊗ B₀ ⟶ R.obj (X ⊗ L.obj B₀) :=
      (β_ (R.obj X) B₀).hom ≫
        (adj.unit.app B₀ ▷ R.obj X) ≫
        Functor.LaxMonoidal.μ R (L.obj B₀) X ≫
        R.map (β_ (L.obj B₀) X).hom
    have hh : h = adj.unit.app B₀ ≫ R.map c :=
      Adjunction.homEquiv_apply adj B₀ (D ⊗ H) c
    have ht0 : ((ihom.adjunction (R.obj X)).homEquiv B₀ U).symm s =
        C1 ≫ R.map g ≫ tr := by
      have hQ := Functor.LaxMonoidal.μ_natural_left R c X
      have hmap : R.map (c ▷ X) ≫ R.map (traceEvalPair X H) =
          R.map ((c ▷ X) ≫ traceEvalPair X H) :=
        (Functor.map_comp _ _ _).symm
      have hcalc :
          ((β_ (R.obj X) B₀).hom ≫
              (adj.unit.app B₀ ▷ R.obj X ≫ R.map c ▷ R.obj X)) ≫
            (Functor.LaxMonoidal.μ R (D ⊗ H) X ≫
              R.map (traceEvalPair X H) ≫ tr) =
          C1 ≫ R.map g ≫ tr := by
        calc
          ((β_ (R.obj X) B₀).hom ≫
              (adj.unit.app B₀ ▷ R.obj X ≫ R.map c ▷ R.obj X)) ≫
            (Functor.LaxMonoidal.μ R (D ⊗ H) X ≫
              R.map (traceEvalPair X H) ≫ tr)
            = (β_ (R.obj X) B₀).hom ≫
                (adj.unit.app B₀ ▷ R.obj X) ≫
                ((R.map c ▷ R.obj X) ≫ Functor.LaxMonoidal.μ R (D ⊗ H) X) ≫
                (R.map (traceEvalPair X H) ≫ tr) := by
                simp only [Category.assoc]
          _ = (β_ (R.obj X) B₀).hom ≫
                (adj.unit.app B₀ ▷ R.obj X) ≫
                (Functor.LaxMonoidal.μ R (L.obj B₀) X ≫ R.map (c ▷ X)) ≫
                (R.map (traceEvalPair X H) ≫ tr) := by rw [hQ]
          _ = (β_ (R.obj X) B₀).hom ≫
                (adj.unit.app B₀ ▷ R.obj X) ≫
                Functor.LaxMonoidal.μ R (L.obj B₀) X ≫
                (R.map (c ▷ X) ≫ R.map (traceEvalPair X H)) ≫ tr := by
                simp only [Category.assoc]
          _ = (β_ (R.obj X) B₀).hom ≫
                (adj.unit.app B₀ ▷ R.obj X) ≫
                Functor.LaxMonoidal.μ R (L.obj B₀) X ≫
                R.map ((c ▷ X) ≫ traceEvalPair X H) ≫ tr := by rw [hmap]
          _ = (β_ (R.obj X) B₀).hom ≫
                (adj.unit.app B₀ ▷ R.obj X) ≫
                Functor.LaxMonoidal.μ R (L.obj B₀) X ≫
                R.map ((β_ (L.obj B₀) X).hom ≫ g) ≫ tr := by rw [h3]
          _ = C1 ≫ R.map g ≫ tr := by
                simp only [C1, Functor.map_comp, Category.assoc]
      rw [hun B₀ s]
      change (R.obj X ◁ (h ≫ δi.hom)) ≫ (ihom.ev (R.obj X)).app U = _
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hδun, ← Category.assoc,
        hstep, hh, comp_whiskerRight]
      simpa only [Category.assoc] using hcalc
    have hC1 : C1 = π := by
      apply (adj.homEquiv (R.obj X ⊗ B₀) (X ⊗ L.obj B₀)).symm.injective
      rw [Equiv.symm_apply_apply]
      rw [Adjunction.homEquiv_counit]
      change L.map C1 ≫ adj.counit.app (X ⊗ L.obj B₀) = q
      have hc_beta : L.map (R.map (β_ (L.obj B₀) X).hom) ≫
          adj.counit.app (X ⊗ L.obj B₀) =
          adj.counit.app (L.obj B₀ ⊗ X) ≫ (β_ (L.obj B₀) X).hom := by
        simpa only [Functor.comp_map, Functor.id_map] using
          adj.counit.naturality (β_ (L.obj B₀) X).hom
      have hμ : L.map (Functor.LaxMonoidal.μ R (L.obj B₀) X) ≫
          adj.counit.app (L.obj B₀ ⊗ X) =
          Functor.OplaxMonoidal.δ L (R.obj (L.obj B₀)) (R.obj X) ≫
            (adj.counit.app (L.obj B₀) ⊗ₘ adj.counit.app X) :=
        Adjunction.map_μ_comp_counit_app_tensor adj (L.obj B₀) X
      have hδnat : L.map (adj.unit.app B₀ ▷ R.obj X) ≫
          Functor.OplaxMonoidal.δ L (R.obj (L.obj B₀)) (R.obj X) =
          Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
            (L.map (adj.unit.app B₀) ▷ L.obj (R.obj X)) := by
        simpa only [Functor.id_obj, Functor.comp_obj] using
          (CategoryTheory.Functor.OplaxMonoidal.δ_natural_left L
            (adj.unit.app B₀) (R.obj X)).symm
      have htri : L.map (adj.unit.app B₀) ≫ adj.counit.app (L.obj B₀) = 𝟙 (L.obj B₀) :=
        Adjunction.left_triangle_components adj B₀
      have hb_tensor : (L.map (adj.unit.app B₀) ▷ L.obj (R.obj X)) ≫
          (adj.counit.app (L.obj B₀) ⊗ₘ adj.counit.app X) =
          (𝟙 (L.obj B₀) ⊗ₘ adj.counit.app X) := by
        rw [MonoidalCategory.whiskerRight_comp_tensorHom, htri]
      have hβnat : (𝟙 (L.obj B₀) ⊗ₘ adj.counit.app X) ≫
          (β_ (L.obj B₀) X).hom =
          (β_ (L.obj B₀) (L.obj (R.obj X))).hom ≫
            (adj.counit.app X ⊗ₘ 𝟙 (L.obj B₀)) := by
        simpa only [MonoidalCategory.id_tensorHom, MonoidalCategory.tensorHom_id,
          Functor.comp_obj, Functor.id_obj] using
          BraidedCategory.braiding_naturality_right (L.obj B₀) (adj.counit.app X)
      have hbraid : ∀ (Y Z : B),
          L.map (β_ Y Z).hom ≫ (Functor.Monoidal.μIso L Z Y).inv =
            (Functor.Monoidal.μIso L Y Z).inv ≫ (β_ (L.obj Y) (L.obj Z)).hom := by
        intro Y Z
        have hbr := CategoryTheory.Functor.LaxBraided.braided (F := L) Y Z
        calc
          L.map (β_ Y Z).hom ≫ (Functor.Monoidal.μIso L Z Y).inv
            = ((Functor.Monoidal.μIso L Y Z).inv ≫
                (Functor.Monoidal.μIso L Y Z).hom) ≫
                L.map (β_ Y Z).hom ≫ (Functor.Monoidal.μIso L Z Y).inv := by
                rw [Iso.inv_hom_id, Category.id_comp]
          _ = (Functor.Monoidal.μIso L Y Z).inv ≫
                ((Functor.Monoidal.μIso L Y Z).hom ≫
                  L.map (β_ Y Z).hom) ≫
                (Functor.Monoidal.μIso L Z Y).inv := by
                simp only [Category.assoc]
          _ = (Functor.Monoidal.μIso L Y Z).inv ≫
                ((β_ (L.obj Y) (L.obj Z)).hom ≫
                  (Functor.Monoidal.μIso L Z Y).hom) ≫
                (Functor.Monoidal.μIso L Z Y).inv := by
                have hbr' : (Functor.Monoidal.μIso L Y Z).hom ≫
                    L.map (β_ Y Z).hom =
                    (β_ (L.obj Y) (L.obj Z)).hom ≫
                    (Functor.Monoidal.μIso L Z Y).hom := by
                  simpa only [Functor.Monoidal.μIso_hom] using hbr
                rw [hbr']
          _ = (Functor.Monoidal.μIso L Y Z).inv ≫
                (β_ (L.obj Y) (L.obj Z)).hom := by
                simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      have h1 : L.map C1 ≫ adj.counit.app (X ⊗ L.obj B₀) =
          L.map (β_ (R.obj X) B₀).hom ≫
            L.map (adj.unit.app B₀ ▷ R.obj X) ≫
            L.map (Functor.LaxMonoidal.μ R (L.obj B₀) X) ≫
            (L.map (R.map (β_ (L.obj B₀) X).hom) ≫
              adj.counit.app (X ⊗ L.obj B₀)) := by
        dsimp only [C1]
        simp only [Functor.map_comp, Category.assoc]
      have h2 : L.map (R.map (β_ (L.obj B₀) X).hom) ≫
          adj.counit.app (X ⊗ L.obj B₀) =
          adj.counit.app (L.obj B₀ ⊗ X) ≫ (β_ (L.obj B₀) X).hom := hc_beta
      have h3 : L.map (adj.unit.app B₀ ▷ R.obj X) ≫
          L.map (Functor.LaxMonoidal.μ R (L.obj B₀) X) ≫
          adj.counit.app (L.obj B₀ ⊗ X) =
          Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
            (𝟙 (L.obj B₀) ⊗ₘ adj.counit.app X) := by
        rw [hμ, ← Category.assoc, hδnat, Category.assoc, hb_tensor]
      have h5 : L.map (β_ (R.obj X) B₀).hom ≫
          Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
          (β_ (L.obj B₀) (L.obj (R.obj X))).hom =
          Functor.OplaxMonoidal.δ L (R.obj X) B₀ := by
        have hb := hbraid (R.obj X) B₀
        have hsym := SymmetricCategory.symmetry (L.obj (R.obj X)) (L.obj B₀)
        calc
          L.map (β_ (R.obj X) B₀).hom ≫
              Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
              (β_ (L.obj B₀) (L.obj (R.obj X))).hom
            = L.map (β_ (R.obj X) B₀).hom ≫
                (Functor.Monoidal.μIso L B₀ (R.obj X)).inv ≫
                (β_ (L.obj B₀) (L.obj (R.obj X))).hom := by
                rw [Functor.Monoidal.μIso_inv]
          _ = ((Functor.Monoidal.μIso L (R.obj X) B₀).inv ≫
                (β_ (L.obj (R.obj X)) (L.obj B₀)).hom) ≫
                (β_ (L.obj B₀) (L.obj (R.obj X))).hom := by
                rw [← Category.assoc, hb]
          _ = (Functor.Monoidal.μIso L (R.obj X) B₀).inv := by
                rw [Category.assoc, hsym, Category.comp_id]
          _ = Functor.OplaxMonoidal.δ L (R.obj X) B₀ := by
                rw [Functor.Monoidal.μIso_inv]
      calc
        L.map C1 ≫ adj.counit.app (X ⊗ L.obj B₀)
          = L.map (β_ (R.obj X) B₀).hom ≫
              L.map (adj.unit.app B₀ ▷ R.obj X) ≫
              L.map (Functor.LaxMonoidal.μ R (L.obj B₀) X) ≫
              (adj.counit.app (L.obj B₀ ⊗ X) ≫ (β_ (L.obj B₀) X).hom) := by
              rw [h1, h2]
        _ = L.map (β_ (R.obj X) B₀).hom ≫
              (L.map (adj.unit.app B₀ ▷ R.obj X) ≫
                L.map (Functor.LaxMonoidal.μ R (L.obj B₀) X) ≫
                adj.counit.app (L.obj B₀ ⊗ X)) ≫
              (β_ (L.obj B₀) X).hom := by
              simp only [Category.assoc]
        _ = L.map (β_ (R.obj X) B₀).hom ≫
              (Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
                (𝟙 (L.obj B₀) ⊗ₘ adj.counit.app X)) ≫
              (β_ (L.obj B₀) X).hom := by rw [h3]
        _ = L.map (β_ (R.obj X) B₀).hom ≫
              Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
              ((𝟙 (L.obj B₀) ⊗ₘ adj.counit.app X) ≫
                (β_ (L.obj B₀) X).hom) := by
              simp only [Category.assoc]
        _ = L.map (β_ (R.obj X) B₀).hom ≫
              Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
              ((β_ (L.obj B₀) (L.obj (R.obj X))).hom ≫
                (adj.counit.app X ⊗ₘ 𝟙 (L.obj B₀))) := by
              rw [hβnat]
        _ = (L.map (β_ (R.obj X) B₀).hom ≫
              Functor.OplaxMonoidal.δ L B₀ (R.obj X) ≫
              (β_ (L.obj B₀) (L.obj (R.obj X))).hom) ≫
              (adj.counit.app X ⊗ₘ 𝟙 (L.obj B₀)) := by
              simp only [Category.assoc]
        _ = Functor.OplaxMonoidal.δ L (R.obj X) B₀ ≫
              (adj.counit.app X ⊗ₘ 𝟙 (L.obj B₀)) := by rw [h5]
        _ = q := by
              dsimp only [q]
              rw [Functor.Monoidal.μIso_inv]
    have hmain : e5 (e4 (e3 (e2 (e1 g)))) = R.map g ≫ tr := by
      rw [hval]
      change πi.inv ≫ ((ihom.adjunction (R.obj X)).homEquiv B₀ U).symm s = _
      rw [ht0, hC1]
      rw [← Category.assoc]
      change (πi.inv ≫ πi.hom) ≫ R.map g ≫ tr = R.map g ≫ tr
      rw [πi.inv_hom_id, Category.id_comp]
    exact hmain
  have hbij : Function.Bijective (e5 ∘ e4 ∘ e3 ∘ e2 ∘ e1) :=
    e5.bijective.comp (e4.bijective.comp (e3.bijective.comp (e2.bijective.comp e1.bijective)))
  have hfun : (e5 ∘ e4 ∘ e3 ∘ e2 ∘ e1) =
      fun g : X ⊗ L.obj B₀ ⟶ H => R.map g ≫ tr := by
    funext g
    exact hcomp g
  rw [hfun] at hbij
  exact hbij

end HodgeAtoms.Stack
