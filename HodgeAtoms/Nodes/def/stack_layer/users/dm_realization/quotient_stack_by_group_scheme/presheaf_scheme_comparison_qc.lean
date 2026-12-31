module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.scheme_comparison_qc

/-!
# Presheaf change of presentation for the scheme comparison criterion

Transport a monomorphism between pullbacks for arbitrary presheaves `A`, `B` identified with
`h_E`, `h_D` (respecting base and source maps) to the representable pullbacks, and apply
`schemeComparison_isQuasiCompactHom`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Generic presheaf form of the scheme comparison criterion: with `eA : A ≅ h_E` and
`eB : B ≅ h_D` respecting the base maps to `h_T` and the source maps to `h_P`, a monomorphism
`m` over `A` from `pullback q aT` to `pullback bT aT` whose pointwise range is exactly the
pairs with equal image in `h_P` implies `q` is quasi-compact. -/
@[blueprint "def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.presheaf_scheme_comparison_qc"]
theorem presheafSchemeComparison_isQuasiCompactHom {E D T P : Scheme.{u}} [QuasiSeparatedSpace P]
    {A B F : SchemePresheaf.{u}}
    {aT : A ⟶ yoneda.obj T} {aP : A ⟶ yoneda.obj P}
    {bT : B ⟶ yoneda.obj T} {bP : B ⟶ yoneda.obj P}
    {eA : A ≅ yoneda.obj E} {eB : B ≅ yoneda.obj D}
    (v : E ⟶ T) (w : D ⟶ T) [QuasiCompact w] (x : E ⟶ P) (y : D ⟶ P)
    (hflat : Flat v) (hsurjective : Surjective v) (hlfp : LocallyOfFinitePresentation v)
    (heA_T : eA.hom ≫ yoneda.map v = aT) (heA_P : eA.hom ≫ yoneda.map x = aP)
    (heB_T : eB.hom ≫ yoneda.map w = bT) (heB_P : eB.hom ≫ yoneda.map y = bP)
    {q : F ⟶ yoneda.obj T}
    {m : pullback q aT ⟶ pullback bT aT} [Mono m]
    (hm_snd : m ≫ pullback.snd bT aT = pullback.snd q aT)
    (hrange : ∀ (U : Scheme.{u}) (b : (pullback bT aT).obj (Opposite.op U)),
      (∃ c : (pullback q aT).obj (Opposite.op U), m.app (Opposite.op U) c = b) ↔
      ((pullback.fst bT aT ≫ bP).app (Opposite.op U) b =
        (pullback.snd bT aT ≫ aP).app (Opposite.op U) b)) :
    IsQuasiCompactHom q := by
  -- Inverse base compatibilities for `eA` and `eB`.
  have heAinv_T : eA.inv ≫ aT = yoneda.map v := by
    rw [← heA_T, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have heBinv_T : eB.inv ≫ bT = yoneda.map w := by
    rw [← heB_T, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- Pointwise form of a two-sided inverse pair of presheaf morphisms, proved once and
  -- reused for every transport below.
  have app_comp_id : ∀ {X Y : SchemePresheaf.{u}} (φ : X ⟶ Y) (ψ : Y ⟶ X),
      φ ≫ ψ = 𝟙 X → ∀ (Z : Scheme.{u}ᵒᵖ) (a : X.obj Z), ψ.app Z (φ.app Z a) = a := by
    intro X Y φ ψ h Z a
    have hh := ConcreteCategory.congr_hom (NatTrans.congr_app h Z) a
    simpa using hh
  -- The four pullback transport maps induced by `eA`, `eB` and their inverses.
  set φL : pullback q aT ⟶ pullback q (yoneda.map v) :=
    pullback.map q aT q (yoneda.map v) (𝟙 F) eA.hom (𝟙 _) (by simp)
      (by simpa using heA_T.symm) with hφL
  set ψL : pullback q (yoneda.map v) ⟶ pullback q aT :=
    pullback.map q (yoneda.map v) q aT (𝟙 F) eA.inv (𝟙 _) (by simp)
      (by simpa using heAinv_T.symm) with hψL
  set φR : pullback bT aT ⟶ pullback (yoneda.map w) (yoneda.map v) :=
    pullback.map bT aT (yoneda.map w) (yoneda.map v) eB.hom eA.hom (𝟙 _)
      (by simpa using heB_T.symm) (by simpa using heA_T.symm) with hφR
  set ψR : pullback (yoneda.map w) (yoneda.map v) ⟶ pullback bT aT :=
    pullback.map (yoneda.map w) (yoneda.map v) bT aT eB.inv eA.inv (𝟙 _)
      (by simpa using heBinv_T.symm) (by simpa using heAinv_T.symm) with hψR
  haveI : IsIso φL := by rw [hφL]; infer_instance
  haveI : IsIso ψL := by rw [hψL]; infer_instance
  haveI : IsIso φR := by rw [hφR]; infer_instance
  haveI : IsIso ψR := by rw [hψR]; infer_instance
  -- First and second projection compatibilities for the transport maps, proved once.
  have hφL_fst : φL ≫ pullback.fst q (yoneda.map v) = pullback.fst q aT := by
    rw [hφL]; simp
  have hφL_snd : φL ≫ pullback.snd q (yoneda.map v) = pullback.snd q aT ≫ eA.hom := by
    rw [hφL]; simp
  have hψL_fst : ψL ≫ pullback.fst q aT = pullback.fst q (yoneda.map v) := by
    rw [hψL]; simp
  have hψL_snd : ψL ≫ pullback.snd q aT = pullback.snd q (yoneda.map v) ≫ eA.inv := by
    rw [hψL]; simp
  have hφR_fst : φR ≫ pullback.fst (yoneda.map w) (yoneda.map v) =
      pullback.fst bT aT ≫ eB.hom := by
    rw [hφR]; simp
  have hφR_snd : φR ≫ pullback.snd (yoneda.map w) (yoneda.map v) =
      pullback.snd bT aT ≫ eA.hom := by
    rw [hφR]; simp
  have hψR_fst : ψR ≫ pullback.fst bT aT =
      pullback.fst (yoneda.map w) (yoneda.map v) ≫ eB.inv := by
    rw [hψR]; simp
  have hψR_snd : ψR ≫ pullback.snd bT aT =
      pullback.snd (yoneda.map w) (yoneda.map v) ≫ eA.inv := by
    rw [hψR]; simp
  -- Associated forms, in the right-nested shape produced by `Category.assoc` normalisation.
  have hψL_snd_assoc : ψL ≫ pullback.snd q aT ≫ eA.hom = pullback.snd q (yoneda.map v) := by
    rw [← Category.assoc, hψL_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hφL_snd_assoc : φL ≫ pullback.snd q (yoneda.map v) ≫ eA.inv = pullback.snd q aT := by
    rw [← Category.assoc, hφL_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hψR_fst_assoc : ψR ≫ pullback.fst bT aT ≫ eB.hom =
      pullback.fst (yoneda.map w) (yoneda.map v) := by
    rw [← Category.assoc, hψR_fst, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hψR_snd_assoc : ψR ≫ pullback.snd bT aT ≫ eA.hom =
      pullback.snd (yoneda.map w) (yoneda.map v) := by
    rw [← Category.assoc, hψR_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hφR_fst_assoc : φR ≫ pullback.fst (yoneda.map w) (yoneda.map v) ≫ eB.inv =
      pullback.fst bT aT := by
    rw [← Category.assoc, hφR_fst, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hφR_snd_assoc : φR ≫ pullback.snd (yoneda.map w) (yoneda.map v) ≫ eA.inv =
      pullback.snd bT aT := by
    rw [← Category.assoc, hφR_snd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- The transport maps are two-sided inverses, by the pullback universal property.
  have hψLφL : ψL ≫ φL = 𝟙 _ := by
    apply pullback.hom_ext <;> simp only [Category.assoc, hφL_fst, hφL_snd, hψL_fst,
      hψL_snd_assoc, Category.id_comp]
  have hφLψL : φL ≫ ψL = 𝟙 _ := by
    apply pullback.hom_ext <;> simp only [Category.assoc, hψL_fst, hψL_snd, hφL_fst,
      hφL_snd_assoc, Category.id_comp]
  have hψRφR : ψR ≫ φR = 𝟙 _ := by
    apply pullback.hom_ext <;> simp only [Category.assoc, hφR_fst, hφR_snd,
      hψR_fst_assoc, hψR_snd_assoc, Category.id_comp]
  have hφRψR : φR ≫ ψR = 𝟙 _ := by
    apply pullback.hom_ext <;> simp only [Category.assoc, hψR_fst, hψR_snd,
      hφR_fst_assoc, hφR_snd_assoc, Category.id_comp]
  -- The transported monomorphism over `h_E`.
  set m' : pullback q (yoneda.map v) ⟶ pullback (yoneda.map w) (yoneda.map v) :=
    ψL ≫ m ≫ φR with hm'
  haveI : Mono m' := by rw [hm']; infer_instance
  have hm'app : ∀ (Z : Scheme.{u}ᵒᵖ) (a' : (pullback q (yoneda.map v)).obj Z),
      m'.app Z a' = φR.app Z (m.app Z (ψL.app Z a')) := by
    intro Z a'
    simp [hm']
  have hmE' : m' ≫ pullback.snd (yoneda.map w) (yoneda.map v) =
      pullback.snd q (yoneda.map v) := by
    calc m' ≫ pullback.snd (yoneda.map w) (yoneda.map v)
        = ψL ≫ m ≫ (φR ≫ pullback.snd (yoneda.map w) (yoneda.map v)) := by
          simp only [hm', Category.assoc]
      _ = ψL ≫ m ≫ (pullback.snd bT aT ≫ eA.hom) := by rw [hφR_snd]
      _ = ψL ≫ ((m ≫ pullback.snd bT aT) ≫ eA.hom) := by simp only [Category.assoc]
      _ = ψL ≫ (pullback.snd q aT ≫ eA.hom) := by rw [hm_snd]
      _ = (ψL ≫ pullback.snd q aT) ≫ eA.hom := by rw [Category.assoc]
      _ = (pullback.snd q (yoneda.map v) ≫ eA.inv) ≫ eA.hom := by rw [hψL_snd]
      _ = pullback.snd q (yoneda.map v) ≫ (eA.inv ≫ eA.hom) := by rw [Category.assoc]
      _ = pullback.snd q (yoneda.map v) := by
          rw [Iso.inv_hom_id, Category.comp_id]
  -- Transport of the pointwise range hypothesis.
  have hrange' : ∀ (U : Scheme.{u})
      (b' : (pullback (yoneda.map w) (yoneda.map v)).obj (Opposite.op U)),
      (∃ a' : (pullback q (yoneda.map v)).obj (Opposite.op U),
        m'.app (Opposite.op U) a' = b') ↔
      ((pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ y =
        (pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ x) := by
    intro U b'
    set b : (pullback bT aT).obj (Opposite.op U) :=
      ψR.app (Opposite.op U) b' with hb
    have hsrc_fst : (pullback.fst bT aT ≫ bP).app (Opposite.op U) b =
        (pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ y := by
      have h1 : (pullback.fst bT aT).app (Opposite.op U) b =
          eB.inv.app (Opposite.op U)
            ((pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b') := by
        have hh := ConcreteCategory.congr_hom
          (NatTrans.congr_app hψR_fst (Opposite.op U)) b'
        simpa [hb] using hh
      have h2 : eB.hom.app (Opposite.op U)
          ((pullback.fst bT aT).app (Opposite.op U) b) =
          (pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' := by
        rw [h1]
        exact app_comp_id eB.inv eB.hom (Iso.inv_hom_id eB) _ _
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app heB_P (Opposite.op U))
        ((pullback.fst bT aT).app (Opposite.op U) b)
      calc (pullback.fst bT aT ≫ bP).app (Opposite.op U) b
          = bP.app (Opposite.op U) ((pullback.fst bT aT).app (Opposite.op U) b) := by simp
        _ = eB.hom.app (Opposite.op U) ((pullback.fst bT aT).app (Opposite.op U) b) ≫ y := by
          simpa using h3.symm
        _ = (pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ y := by
          rw [h2]
    have hsrc_snd : (pullback.snd bT aT ≫ aP).app (Opposite.op U) b =
        (pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ x := by
      have h1 : (pullback.snd bT aT).app (Opposite.op U) b =
          eA.inv.app (Opposite.op U)
            ((pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b') := by
        have hh := ConcreteCategory.congr_hom
          (NatTrans.congr_app hψR_snd (Opposite.op U)) b'
        simpa [hb] using hh
      have h2 : eA.hom.app (Opposite.op U)
          ((pullback.snd bT aT).app (Opposite.op U) b) =
          (pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' := by
        rw [h1]
        exact app_comp_id eA.inv eA.hom (Iso.inv_hom_id eA) _ _
      have h3 := ConcreteCategory.congr_hom (NatTrans.congr_app heA_P (Opposite.op U))
        ((pullback.snd bT aT).app (Opposite.op U) b)
      calc (pullback.snd bT aT ≫ aP).app (Opposite.op U) b
          = aP.app (Opposite.op U) ((pullback.snd bT aT).app (Opposite.op U) b) := by simp
        _ = eA.hom.app (Opposite.op U) ((pullback.snd bT aT).app (Opposite.op U) b) ≫ x := by
          simpa using h3.symm
        _ = (pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ x := by
          rw [h2]
    have hiff : (∃ a' : (pullback q (yoneda.map v)).obj (Opposite.op U),
          m'.app (Opposite.op U) a' = b') ↔
        (∃ c : (pullback q aT).obj (Opposite.op U), m.app (Opposite.op U) c = b) := by
      constructor
      · rintro ⟨a', ha'⟩
        refine ⟨ψL.app (Opposite.op U) a', ?_⟩
        have h2 : ψR.app (Opposite.op U) (m'.app (Opposite.op U) a') = b := by
          rw [ha', hb]
        have h3 : ψR.app (Opposite.op U) (m'.app (Opposite.op U) a') =
            m.app (Opposite.op U) (ψL.app (Opposite.op U) a') := by
          rw [hm'app]
          exact app_comp_id φR ψR hφRψR _ _
        exact h3.symm.trans h2
      · rintro ⟨c, hc⟩
        refine ⟨φL.app (Opposite.op U) c, ?_⟩
        have e1 : ψL.app (Opposite.op U) (φL.app (Opposite.op U) c) = c :=
          app_comp_id φL ψL hφLψL _ _
        have e2 : m'.app (Opposite.op U) (φL.app (Opposite.op U) c) =
            φR.app (Opposite.op U) (m.app (Opposite.op U) c) := by
          rw [hm'app, e1]
        rw [e2, hc, hb]
        exact app_comp_id ψR φR hψRφR _ _
    calc (∃ a' : (pullback q (yoneda.map v)).obj (Opposite.op U),
            m'.app (Opposite.op U) a' = b') ↔
          (∃ c : (pullback q aT).obj (Opposite.op U), m.app (Opposite.op U) c = b) := hiff
      _ ↔ ((pullback.fst bT aT ≫ bP).app (Opposite.op U) b =
            (pullback.snd bT aT ≫ aP).app (Opposite.op U) b) := hrange U b
      _ ↔ ((pullback.fst (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ y =
            (pullback.snd (yoneda.map w) (yoneda.map v)).app (Opposite.op U) b' ≫ x) := by
          simp only [hsrc_fst, hsrc_snd]
  exact schemeComparison_isQuasiCompactHom v w x y hflat hsurjective hlfp q hmE' hrange'

end HodgeAtoms.Stack
