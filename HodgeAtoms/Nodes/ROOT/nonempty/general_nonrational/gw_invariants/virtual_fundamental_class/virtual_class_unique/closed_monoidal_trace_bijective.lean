module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import TauCeti.CategoryTheory.Monoidal.Rigid.Closed

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed

namespace HodgeAtoms.Stack

universe v u v' u'

/-- The evaluation pairing `((ihom X).obj 𝟙 ⊗ H) ⊗ X ⟶ H` in a closed braided monoidal
category: swap the two tensor factors, apply the internal-Hom evaluation `X ⊗ ihom X 𝟙 ⟶ 𝟙`
to the `X`-factor, and use the left unitor on `H`. -/
@[blueprint "HodgeAtoms.Stack.traceEvalPair"]
def traceEvalPair {A : Type u} [Category.{v} A] [MonoidalCategory.{v} A] [BraidedCategory.{v} A]
    [MonoidalClosed.{v} A] (X H : A) : (((ihom X).obj (𝟙_ A) ⊗ H) ⊗ X) ⟶ H :=
  (β_ ((ihom X).obj (𝟙_ A) ⊗ H) X).hom ≫ (α_ X ((ihom X).obj (𝟙_ A)) H).inv ≫
    (((ihom.ev X).app (𝟙_ A)) ▷ H) ≫ (λ_ H).hom

section ClosedMonoidal

variable {A : Type u} [Category.{v} A] [MonoidalCategory.{v} A] [BraidedCategory.{v} A]
  [MonoidalClosed.{v} A]

/-- The pairing `(d ▷ X) ≫ traceEvalPair X H` equals `λ_X ≫ f` when `d` is obtained from
`f : X ⟶ H` by currying and the internal-Hom–dual comparison. -/
theorem traceEvalPair_comp_curry {X H E : A} [ExactPairing E X] (f : X ⟶ H) :
    letI : ExactPairing ((ihom X).obj (𝟙_ A)) X := TauCeti.exactPairingIhomUnit E X
    (((ihom.adjunction X).homEquiv (𝟙_ A) H ((ρ_ X).hom ≫ f) ≫
      (TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H) ▷ X) ≫
      traceEvalPair X H = (λ_ X).hom ≫ f := by
  letI : ExactPairing ((ihom X).obj (𝟙_ A)) X := TauCeti.exactPairingIhomUnit E X
  set c : 𝟙_ A ⟶ (ihom X).obj H := (ihom.adjunction X).homEquiv (𝟙_ A) H ((ρ_ X).hom ≫ f) with hc
  set d : 𝟙_ A ⟶ (ihom X).obj (𝟙_ A) ⊗ H :=
    c ≫ (TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H with hd
  show (d ▷ X) ≫ traceEvalPair X H = (λ_ X).hom ≫ f
  have hdb : ((TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H ▷ X) ≫
      traceEvalPair X H =
      (β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H := by
    have hb : ((TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H ▷ X) ≫
        (β_ ((ihom X).obj (𝟙_ A) ⊗ H) X).hom =
        (β_ ((ihom X).obj H) X).hom ≫
          (X ◁ (TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H) :=
      BraidedCategory.braiding_naturality_left _ _
    calc ((TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H ▷ X) ≫
          traceEvalPair X H
        = (((TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H ▷ X) ≫
            (β_ ((ihom X).obj (𝟙_ A) ⊗ H) X).hom) ≫
            (α_ X ((ihom X).obj (𝟙_ A)) H).inv ≫
              (((ihom.ev X).app (𝟙_ A)) ▷ H) ≫ (λ_ H).hom := by
              simp only [traceEvalPair, Category.assoc]
      _ = ((β_ ((ihom X).obj H) X).hom ≫
            (X ◁ (TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H)) ≫
            (α_ X ((ihom X).obj (𝟙_ A)) H).inv ≫
              (((ihom.ev X).app (𝟙_ A)) ▷ H) ≫ (λ_ H).hom := by rw [hb]
      _ = (β_ ((ihom X).obj H) X).hom ≫
            ((X ◁ (TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H) ≫
            (α_ X ((ihom X).obj (𝟙_ A)) H).inv ≫
              (((ihom.ev X).app (𝟙_ A)) ▷ H) ≫ (λ_ H).hom) := by
              simp only [Category.assoc]
      _ = (β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H := by
              rw [← TauCeti.exactPairingIhomUnit_evaluation (D := E) (Y := X)]
              rw [TauCeti.whiskerLeft_ihomIsoTensorLeft_hom_app_comp_evaluation]
  have hdb2 : (c ▷ X) ≫ ((β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H) =
      (λ_ X).hom ≫ f := by
    have h3 : (c ▷ X) ≫ (β_ ((ihom X).obj H) X).hom = (β_ (𝟙_ A) X).hom ≫ X ◁ c :=
      BraidedCategory.braiding_naturality_left c X
    have h4 : (X ◁ c) ≫ (ihom.ev X).app H = (ρ_ X).hom ≫ f := by
      have hcun : MonoidalClosed.uncurry c = (X ◁ c) ≫ (ihom.ev X).app H :=
        MonoidalClosed.uncurry_eq c
      rw [← hcun]
      have hcc : c = MonoidalClosed.curry ((ρ_ X).hom ≫ f) := rfl
      rw [hcc]
      exact MonoidalClosed.uncurry_curry ((ρ_ X).hom ≫ f)
    have h5 : (β_ (𝟙_ A) X).hom ≫ (ρ_ X).hom = (λ_ X).hom := by
      rw [braiding_tensorUnit_left]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc (c ▷ X) ≫ ((β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H)
        = ((c ▷ X) ≫ (β_ ((ihom X).obj H) X).hom) ≫ (ihom.ev X).app H := by
            rw [Category.assoc]
      _ = (β_ (𝟙_ A) X).hom ≫ X ◁ c ≫ (ihom.ev X).app H := by rw [h3, Category.assoc]
      _ = (β_ (𝟙_ A) X).hom ≫ ((ρ_ X).hom ≫ f) := by rw [h4]
      _ = ((β_ (𝟙_ A) X).hom ≫ (ρ_ X).hom) ≫ f := by rw [Category.assoc]
      _ = (λ_ X).hom ≫ f := by rw [h5]
  calc (d ▷ X) ≫ traceEvalPair X H
      = ((c ▷ X) ≫ ((TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H ▷ X)) ≫
          traceEvalPair X H := by
            rw [hd, comp_whiskerRight]
      _ = (c ▷ X) ≫ (((TauCeti.ihomIsoTensorLeft ((ihom X).obj (𝟙_ A)) X).hom.app H ▷ X) ≫
            traceEvalPair X H) := by rw [Category.assoc]
      _ = (c ▷ X) ≫ ((β_ ((ihom X).obj H) X).hom ≫ (ihom.ev X).app H) := by rw [hdb]
      _ = (λ_ X).hom ≫ f := hdb2

end ClosedMonoidal

/-- If the trace-duality morphism is an isomorphism, composing with it is bijective on maps
into the shift source: the abstract form of property (i) of the trace-pair comparison. -/
@[blueprint "HodgeAtoms.Stack.bijective_comp_traceDuality_iso"]
theorem bijective_comp_traceDuality_iso
    {A : Type u} [Category.{v} A] [MonoidalCategory.{v} A] [BraidedCategory.{v} A] [MonoidalClosed.{v} A]
    {B : Type u'} [Category.{v'} B] [MonoidalCategory.{v'} B] [BraidedCategory.{v'} B]
    [MonoidalClosed.{v'} B]
    (L : B ⥤ A) (R : A ⥤ B) (adj : L ⊣ R) [L.Monoidal]
    {X H E : A} [ExactPairing E X] {U : B}
    (tr : R.obj H ⟶ U)
    (hδ : IsIso (HodgeAtoms.traceDualityMorphism adj (traceEvalPair X H) tr)) :
    Function.Bijective (fun f : X ⟶ H => R.map f ≫ tr) := by
  letI : ExactPairing ((ihom X).obj (𝟙_ A)) X := TauCeti.exactPairingIhomUnit E X
  let D : A := (ihom X).obj (𝟙_ A)
  let e1 : (X ⟶ H) ≃ (𝟙_ A ⟶ D ⊗ H) :=
    { toFun := fun f =>
        (ihom.adjunction X).homEquiv (𝟙_ A) H ((ρ_ X).hom ≫ f) ≫
          (TauCeti.ihomIsoTensorLeft D X).hom.app H
      invFun := fun d =>
        let c : 𝟙_ A ⟶ (ihom X).obj H := d ≫ (TauCeti.ihomIsoTensorLeft D X).inv.app H
        let g : X ⊗ (𝟙_ A) ⟶ H := ((ihom.adjunction X).homEquiv (𝟙_ A) H).symm c
        (ρ_ X).inv ≫ g
      left_inv := by
        intro f
        dsimp only
        have h1 : ((ihom.adjunction X).homEquiv (𝟙_ A) H ((ρ_ X).hom ≫ f) ≫
            (TauCeti.ihomIsoTensorLeft D X).hom.app H) ≫
            (TauCeti.ihomIsoTensorLeft D X).inv.app H =
            (ihom.adjunction X).homEquiv (𝟙_ A) H ((ρ_ X).hom ≫ f) :=
          (Category.assoc _ _ _).trans ((congrArg (fun k => (ihom.adjunction X).homEquiv (𝟙_ A) H ((ρ_ X).hom ≫ f) ≫ k)
            (Iso.hom_inv_id_app _ _)).trans (Category.comp_id _))
        rw [h1, Equiv.symm_apply_apply]
        exact Iso.inv_hom_id_assoc (ρ_ X) f
      right_inv := by
        intro d
        dsimp only
        set g : X ⊗ (𝟙_ A) ⟶ H :=
          ((ihom.adjunction X).homEquiv (𝟙_ A) H).symm
            (d ≫ (TauCeti.ihomIsoTensorLeft D X).inv.app H) with hg
        have h1 : (ρ_ X).hom ≫ ((ρ_ X).inv ≫ g) = g := Iso.hom_inv_id_assoc (ρ_ X) g
        rw [h1]
        change ((ihom.adjunction X).homEquiv (𝟙_ A) H) (g) ≫
          (TauCeti.ihomIsoTensorLeft D X).hom.app H = d
        rw [hg]
        change ((ihom.adjunction X).homEquiv (𝟙_ A) H)
            (((ihom.adjunction X).homEquiv (𝟙_ A) H).symm
              (d ≫ (TauCeti.ihomIsoTensorLeft D X).inv.app H)) ≫
          (TauCeti.ihomIsoTensorLeft D X).hom.app H = d
        rw [Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id_app]
        simp }
  let e2 : (𝟙_ A ⟶ D ⊗ H) ≃ (𝟙_ B ⟶ R.obj (D ⊗ H)) :=
    { toFun := fun d => adj.homEquiv (𝟙_ B) (D ⊗ H) ((Functor.Monoidal.εIso L).inv ≫ d)
      invFun := fun s => (Functor.Monoidal.εIso L).hom ≫ (adj.homEquiv (𝟙_ B) (D ⊗ H)).symm s
      left_inv := by
        intro d; dsimp only
        rw [Equiv.symm_apply_apply, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
      right_inv := by
        intro s; dsimp only
        have h1 : (Functor.Monoidal.εIso L).inv ≫ ((Functor.Monoidal.εIso L).hom ≫
            (adj.homEquiv (𝟙_ B) (D ⊗ H)).symm s) =
            (adj.homEquiv (𝟙_ B) (D ⊗ H)).symm s :=
          Iso.inv_hom_id_assoc _ _
        rw [h1, Equiv.apply_symm_apply] }
  haveI := hδ
  let δi : R.obj (D ⊗ H) ≅ (ihom (R.obj X)).obj U :=
    asIso (HodgeAtoms.traceDualityMorphism adj (traceEvalPair X H) tr)
  let e3 : (𝟙_ B ⟶ R.obj (D ⊗ H)) ≃ (𝟙_ B ⟶ (ihom (R.obj X)).obj U) :=
    { toFun := fun s => s ≫ δi.hom
      invFun := fun s => s ≫ δi.inv
      left_inv := by intro s; dsimp only; rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      right_inv := by intro s; dsimp only; rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] }
  let e4 : (𝟙_ B ⟶ (ihom (R.obj X)).obj U) ≃ (R.obj X ⟶ U) :=
    { toFun := fun s => (ρ_ (R.obj X)).inv ≫ ((ihom.adjunction (R.obj X)).homEquiv (𝟙_ B) U).symm s
      invFun := fun t => (ihom.adjunction (R.obj X)).homEquiv (𝟙_ B) U ((ρ_ (R.obj X)).hom ≫ t)
      left_inv := by
        intro s; dsimp only
        set g : (R.obj X) ⊗ (𝟙_ B) ⟶ U :=
          ((ihom.adjunction (R.obj X)).homEquiv (𝟙_ B) U).symm s with hg
        have h1 : (ρ_ (R.obj X)).hom ≫ ((ρ_ (R.obj X)).inv ≫ g) = g :=
          Iso.hom_inv_id_assoc (ρ_ (R.obj X)) g
        rw [h1]
        change ((ihom.adjunction (R.obj X)).homEquiv (𝟙_ B) U) g = s
        rw [hg]
        exact Equiv.apply_symm_apply _ s
      right_inv := by
        intro t; dsimp only
        rw [Equiv.symm_apply_apply]
        exact Iso.inv_hom_id_assoc _ _ }
  have hcomp : ∀ f : X ⟶ H, e4 (e3 (e2 (e1 f))) = R.map f ≫ tr := by
    intro f
    -- abbreviations
    set c : 𝟙_ A ⟶ (ihom X).obj H := (ihom.adjunction X).homEquiv (𝟙_ A) H ((ρ_ X).hom ≫ f) with hc
    set d : 𝟙_ A ⟶ D ⊗ H := c ≫ (TauCeti.ihomIsoTensorLeft D X).hom.app H with hd
    set d' : L.obj (𝟙_ B) ⟶ D ⊗ H := (Functor.Monoidal.εIso L).inv ≫ d with hd'
    set s : 𝟙_ B ⟶ R.obj (D ⊗ H) := adj.homEquiv (𝟙_ B) (D ⊗ H) d' with hs
    show (ρ_ (R.obj X)).inv ≫
        ((ihom.adjunction (R.obj X)).homEquiv (𝟙_ B) U).symm (s ≫ δi.hom) = R.map f ≫ tr
    rw [Iso.inv_comp_eq, Equiv.symm_apply_eq]
    rw [← Equiv.symm_apply_eq]
    -- goal: homEquiv.symm (s ≫ δi.hom) = (ρ).hom ≫ R.map f ≫ tr
    -- express homEquiv.symm via uncurry
    letI : R.LaxMonoidal := adj.rightAdjointLaxMonoidal
    have hun : ∀ (Y : B) (g : Y ⟶ (ihom (R.obj X)).obj U),
        ((ihom.adjunction (R.obj X)).homEquiv Y U).symm g =
          (R.obj X ◁ g) ≫ (ihom.ev (R.obj X)).app U := fun Y g =>
      MonoidalClosed.uncurry_eq g
    rw [hun (𝟙_ B)]
    -- split R X ◁ (s ≫ δi.hom)
    have hsplit : (R.obj X ◁ (s ≫ δi.hom)) ≫ (ihom.ev (R.obj X)).app U =
        (R.obj X ◁ s) ≫ ((R.obj X ◁ δi.hom) ≫ (ihom.ev (R.obj X)).app U) := by
      rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [hsplit]
    -- identify the uncurried δi.hom
    have hδun : (R.obj X ◁ δi.hom) ≫ (ihom.ev (R.obj X)).app U =
        (β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
          Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H) ≫ tr := by
      have h := HodgeAtoms.traceDualityMorphism_uncurry adj (traceEvalPair X H) tr
      -- h : homEquiv.symm (traceDualityMorphism ...) = ...
      rw [hun (R.obj (D ⊗ H))] at h
      exact h
    rw [hδun]
    -- push R X ◁ s across the braiding
    have hstep : (R.obj X ◁ s) ≫ (β_ (R.obj X) (R.obj (D ⊗ H))).hom =
        (β_ (R.obj X) (𝟙_ B)).hom ≫ s ▷ R.obj X :=
      BraidedCategory.braiding_naturality_right (R.obj X) s
    have hs' : s = adj.unit.app (𝟙_ B) ≫ R.map d' := by
      rw [hs, Adjunction.homEquiv_apply]
    have h1 : (R.obj X ◁ s) ≫ (β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
        Functor.LaxMonoidal.μ R (D ⊗ H) X =
        (β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X) ≫
          (R.map d' ▷ R.obj X) ≫ Functor.LaxMonoidal.μ R (D ⊗ H) X := by
      rw [← Category.assoc, hstep, hs', comp_whiskerRight, Category.assoc, Category.assoc]
    have h2 : (R.map d' ▷ R.obj X) ≫ Functor.LaxMonoidal.μ R (D ⊗ H) X =
        Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X ≫ R.map (d' ▷ X) :=
      Functor.LaxMonoidal.μ_natural_left R d' X
    have h3 : R.map (d' ▷ X) ≫ R.map (traceEvalPair X H) =
        R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom) ≫ R.map f := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [hd', comp_whiskerRight, hd, hc]
      have hdb := traceEvalPair_comp_curry (E := E) (X := X) (H := H) f
      rw [Category.assoc, hdb]
      simp only [Category.assoc]
    have hid : (β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X) ≫
        Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X ≫
          R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom) = (ρ_ (R.obj X)).hom := by
      -- the monoidal-adjunction braiding identity
      have hunit : Functor.LaxMonoidal.ε R ≫ R.map (Functor.Monoidal.εIso L).hom =
          adj.unit.app (𝟙_ B) := by
        have h := Adjunction.IsMonoidal.leftAdjoint_ε (F := L) (G := R) (adj := adj)
        calc Functor.LaxMonoidal.ε R ≫ R.map (Functor.Monoidal.εIso L).hom
            = (adj.unit.app (𝟙_ B) ≫ R.map (Functor.OplaxMonoidal.η L)) ≫
                R.map (Functor.Monoidal.εIso L).hom := by rw [h]
          _ = adj.unit.app (𝟙_ B) ≫
                R.map (Functor.OplaxMonoidal.η L ≫ (Functor.Monoidal.εIso L).hom) := by
                rw [Category.assoc, ← Functor.map_comp]
          _ = adj.unit.app (𝟙_ B) := by
                have h2 : Functor.OplaxMonoidal.η L ≫ (Functor.Monoidal.εIso L).hom =
                    𝟙 (L.obj (𝟙_ B)) := Iso.inv_hom_id (Functor.Monoidal.εIso L)
                rw [h2]; simp
      rw [← hunit, comp_whiskerRight]
      have hμ : (R.map (Functor.Monoidal.εIso L).hom ▷ R.obj X) ≫
          Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X =
          Functor.LaxMonoidal.μ R (𝟙_ A) X ≫ R.map ((Functor.Monoidal.εIso L).hom ▷ X) :=
        Functor.LaxMonoidal.μ_natural_left R (Functor.Monoidal.εIso L).hom X
      have hmaps : R.map ((Functor.Monoidal.εIso L).hom ▷ X) ≫
          R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom) =
          R.map (λ_ X).hom := by
        rw [← Functor.map_comp]
        congr 1
        rw [← Category.assoc, ← comp_whiskerRight]
        have h1 : (Functor.Monoidal.εIso L).hom ≫ (Functor.Monoidal.εIso L).inv = 𝟙 (𝟙_ A) :=
          Iso.hom_inv_id (Functor.Monoidal.εIso L)
        rw [h1]
        simp
      trans (β_ (R.obj X) (𝟙_ B)).hom ≫ Functor.LaxMonoidal.ε R ▷ R.obj X ≫
          R.map (Functor.Monoidal.εIso L).hom ▷ R.obj X ≫
          Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X ≫
          R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom)
      · simp only [Category.assoc]
      trans (β_ (R.obj X) (𝟙_ B)).hom ≫ Functor.LaxMonoidal.ε R ▷ R.obj X ≫
          ((R.map (Functor.Monoidal.εIso L).hom ▷ R.obj X) ≫
            Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X) ≫
          R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom)
      · simp only [Category.assoc]
      trans (β_ (R.obj X) (𝟙_ B)).hom ≫ Functor.LaxMonoidal.ε R ▷ R.obj X ≫
          (Functor.LaxMonoidal.μ R (𝟙_ A) X ≫ R.map ((Functor.Monoidal.εIso L).hom ▷ X)) ≫
          R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom)
      · rw [hμ]
      trans (β_ (R.obj X) (𝟙_ B)).hom ≫ Functor.LaxMonoidal.ε R ▷ R.obj X ≫
          (Functor.LaxMonoidal.μ R (𝟙_ A) X) ≫ R.map ((Functor.Monoidal.εIso L).hom ▷ X) ≫
          R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom)
      · simp only [Category.assoc]
      trans (β_ (R.obj X) (𝟙_ B)).hom ≫ Functor.LaxMonoidal.ε R ▷ R.obj X ≫
          (Functor.LaxMonoidal.μ R (𝟙_ A) X) ≫ R.map (λ_ X).hom
      · rw [hmaps]
      rw [← Functor.LaxMonoidal.left_unitality]
      rw [braiding_tensorUnit_right]
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have key2 : (R.obj X ◁ s) ≫ (β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
        Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H) =
        (ρ_ (R.obj X)).hom ≫ R.map f := by
      calc (R.obj X ◁ s) ≫ (β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
            Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H)
          = ((R.obj X ◁ s) ≫ (β_ (R.obj X) (R.obj (D ⊗ H))).hom) ≫
              Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H) := by
                rw [Category.assoc]
        _ = ((β_ (R.obj X) (𝟙_ B)).hom ≫ s ▷ R.obj X) ≫
              Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H) := by rw [hstep]
        _ = ((β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X) ≫
              (R.map d' ▷ R.obj X)) ≫ Functor.LaxMonoidal.μ R (D ⊗ H) X ≫
                R.map (traceEvalPair X H) := by rw [hs', comp_whiskerRight]
        _ = ((β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X)) ≫
              ((R.map d' ▷ R.obj X) ≫ Functor.LaxMonoidal.μ R (D ⊗ H) X) ≫
                R.map (traceEvalPair X H) := by simp only [Category.assoc]
        _ = ((β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X)) ≫
              (Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X ≫ R.map (d' ▷ X)) ≫
                R.map (traceEvalPair X H) := by rw [h2]
        _ = ((β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X)) ≫
              (Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X) ≫
                ((R.map (d' ▷ X)) ≫ R.map (traceEvalPair X H)) := by simp only [Category.assoc]
        _ = ((β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X)) ≫
              (Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X) ≫
                (R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom) ≫ R.map f) := by rw [h3]
        _ = ((β_ (R.obj X) (𝟙_ B)).hom ≫ (adj.unit.app (𝟙_ B) ▷ R.obj X) ≫
              Functor.LaxMonoidal.μ R (L.obj (𝟙_ B)) X ≫
                R.map ((Functor.Monoidal.εIso L).inv ▷ X ≫ (λ_ X).hom)) ≫ R.map f := by
                simp only [Category.assoc]
        _ = (ρ_ (R.obj X)).hom ≫ R.map f := by rw [hid]
    have hgoal : (R.obj X ◁ s) ≫ ((β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
        Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H) ≫ tr) =
        (ρ_ (R.obj X)).hom ≫ R.map f ≫ tr := by
      calc (R.obj X ◁ s) ≫ ((β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
            Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H) ≫ tr)
          = ((R.obj X ◁ s) ≫ (β_ (R.obj X) (R.obj (D ⊗ H))).hom ≫
            Functor.LaxMonoidal.μ R (D ⊗ H) X ≫ R.map (traceEvalPair X H)) ≫ tr := by
              simp only [Category.assoc]
        _ = ((ρ_ (R.obj X)).hom ≫ R.map f) ≫ tr := by rw [key2]
        _ = (ρ_ (R.obj X)).hom ≫ R.map f ≫ tr := by simp only [Category.assoc]
    exact hgoal

  have hbij : Function.Bijective (e4 ∘ e3 ∘ e2 ∘ e1) :=
    e4.bijective.comp (e3.bijective.comp (e2.bijective.comp e1.bijective))
  have h : (e4 ∘ e3 ∘ e2 ∘ e1) = fun f : X ⟶ H => R.map f ≫ tr := by
    funext f; exact hcomp f
  rw [h] at hbij
  exact hbij

end HodgeAtoms.Stack
