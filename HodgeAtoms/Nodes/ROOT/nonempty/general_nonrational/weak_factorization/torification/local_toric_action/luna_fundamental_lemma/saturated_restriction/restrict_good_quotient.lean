module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Pullbacks
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
public import HodgeAtoms.Nodes.over_tensor_is_pullback
import TauCeti.CategoryTheory.ConcreteCategory.Basic
import TauCeti.AlgebraicGeometry.Scheme.Opens

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- Transfer of `appLE` sections along a whiskered open immersion: if `φ` and `φ'` are
morphisms out of the tensor products `G ⊗ Y` and `G ⊗ Y'` compatible along the whisker
`(G ◁ iY)` of an open immersion `iY : Y' ⟶ Y`, then pulling a section of `Y` back along
`φ` over an open `U` and transporting it along the whisker agrees with pulling the
corresponding section of `Y'` back along `φ'`. -/
theorem whiskerLeft_appLE_transfer {S : Scheme.{u}} (G : Over S) [GrpObj G]
    {Y Y' : Over S} (iY : Y' ⟶ Y) [IsOpenImmersion iY.left]
    [IsOpenImmersion (G ◁ iY).left]
    (φ : (G ⊗ Y).left ⟶ Y.left) (φ' : (G ⊗ Y').left ⟶ Y'.left)
    (hφ : (G ◁ iY).left ≫ φ = φ' ≫ iY.left)
    (W : Y.left.Opens) (W' : Y'.left.Opens) (hWpre : iY.left ⁻¹ᵁ W = W')
    (U : (G ⊗ Y).left.Opens) (U' : (G ⊗ Y').left.Opens)
    (hUimg : (G ◁ iY).left ''ᵁ U' = U)
    (hle : U ≤ φ ⁻¹ᵁ W) (hle' : U' ≤ φ' ⁻¹ᵁ W')
    (s : Γ(Y.left, W)) (s' : Γ(Y'.left, W'))
    (hsrel : iY.left.app W s =
      Y'.left.presheaf.map (eqToHom hWpre).op s') :
    ((G ◁ iY).left.appIso U').hom
        ((G ⊗ Y).left.presheaf.map (eqToHom hUimg).op (φ.appLE W U hle s)) =
      φ'.appLE W' U' hle' s' := by
  calc ((G ◁ iY).left.appIso U').hom
        ((G ⊗ Y).left.presheaf.map (eqToHom hUimg).op (φ.appLE W U hle s))
      = (G ◁ iY).left.appLE ((G ◁ iY).left ''ᵁ U') U'
          (Scheme.Hom.preimage_image_eq _ _).ge
          ((G ⊗ Y).left.presheaf.map (eqToHom hUimg).op (φ.appLE W U hle s)) := by
        exact congrFun (congrArg (fun ψ : Γ((G ⊗ Y).left, (G ◁ iY).left ''ᵁ U') ⟶
          Γ((G ⊗ Y').left, U') => ⇑ψ)
          (Scheme.Hom.appIso_hom' (f := (G ◁ iY).left) (U := U'))) _
    _ = (G ◁ iY).left.appLE ((G ◁ iY).left ''ᵁ U') U'
          (Scheme.Hom.preimage_image_eq _ _).ge
          (φ.appLE W ((G ◁ iY).left ''ᵁ U') (hUimg.le.trans hle) s) := by
        congr 1
        show (G ⊗ Y).left.presheaf.map (eqToHom hUimg).op
            (φ.appLE W U (hUimg ▸ hUimg.le.trans hle) s) =
          φ.appLE W ((G ◁ iY).left ''ᵁ U') (hUimg.le.trans hle) s
        have h := congrFun (congrArg (fun ψ : Γ(Y.left, W) ⟶
            Γ((G ⊗ Y).left, (G ◁ iY).left ''ᵁ U') => ⇑ψ)
          (Scheme.Hom.appLE_map' (e := hUimg.le.trans hle) (i := hUimg))) s
        simpa only [CategoryTheory.ConcreteCategory.comp_apply] using h
    _ = ((G ◁ iY).left ≫ φ).appLE W U'
          (by rw [Scheme.Hom.comp_preimage]
              exact (Scheme.Hom.preimage_image_eq _ _).ge.trans
                (Scheme.Hom.preimage_mono _ (hUimg.le.trans hle))) s := by
        exact congrFun (congrArg (fun ψ : Γ(Y.left, W) ⟶ Γ((G ⊗ Y').left, U') => ⇑ψ)
          (Scheme.Hom.appLE_comp_appLE (G ◁ iY).left φ W ((G ◁ iY).left ''ᵁ U') U'
            (hUimg.le.trans hle) (Scheme.Hom.preimage_image_eq _ _).ge)) s
    _ = (φ' ≫ iY.left).appLE W U' (by rw [Scheme.Hom.comp_preimage, hWpre]; exact hle') s := by
        exact congrFun (congrArg (fun ψ : Γ(Y.left, W) ⟶ Γ((G ⊗ Y').left, U') => ⇑ψ)
          (Scheme.Hom.congr_appLE _ hφ W U' _ _)) s
    _ = φ'.appLE (iY.left ⁻¹ᵁ W) U' (by rw [hWpre]; exact hle') (iY.left.app W s) := by
        rw [Scheme.Hom.comp_appLE, CategoryTheory.ConcreteCategory.comp_apply]
    _ = φ'.appLE W' U' hle' s' := by
        rw [hsrel]
        show (G ⊗ Y').left.presheaf.map (homOfLE _).op
          (φ'.app (iY.left ⁻¹ᵁ W) (Y'.left.presheaf.map (eqToHom hWpre).op s')) = _
        have hnat : φ'.app (iY.left ⁻¹ᵁ W)
            (Y'.left.presheaf.map (eqToHom hWpre).op s') =
          (G ⊗ Y').left.presheaf.map
            ((TopologicalSpace.Opens.map φ'.base).map (eqToHom hWpre)).op (φ'.app W' s') := by
          have h := congrFun (congrArg (fun ψ : Γ(Y'.left, W') ⟶
              Γ((G ⊗ Y').left, φ' ⁻¹ᵁ (iY.left ⁻¹ᵁ W)) => ⇑ψ)
            (φ'.c.naturality (eqToHom hWpre).op)) s'
          simpa only [CategoryTheory.ConcreteCategory.comp_apply,
            TopCat.Presheaf.pushforward_obj_map, Quiver.Hom.unop_op] using h
        rw [hnat]
        simp only [← CategoryTheory.ConcreteCategory.comp_apply,
          ← CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_trans,
          CategoryTheory.Category.assoc, ← CategoryTheory.op_comp]
        rfl

/-- An affine good quotient restricts to a saturated open: for an open `O` of the
quotient `Q`, the restricted action on `q ⁻¹ᵁ O` has affine good quotient `O` via the
restricted quotient map. The sectionwise criterion transfers along the open inclusions,
since sections over opens of the restricted schemes are sections over the corresponding
opens of the original schemes and invariance over an open contained in `O` is unchanged. -/
theorem affineGoodQuotient_restrict_open {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (Y Q : Over S) (act : ModObj G Y) (q : Y ⟶ Q)
    (hq : act.smul ≫ q = snd G Y ≫ q)
    (hgood : affineGoodQuotient G Y Q act q hq) (O : Q.left.Opens)
    (act' : ModObj G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)))
    (iY : Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom) ⟶ Y) (hiY : iY.left = (q.left ⁻¹ᵁ O).ι)
    (iQ : Over.mk (O.ι ≫ Q.hom) ⟶ Q) (hiQ : iQ.left = O.ι)
    (q' : Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom) ⟶ Over.mk (O.ι ≫ Q.hom))
    (hq' : act'.smul ≫ q' =
      snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)) ≫ q')
    (hmod : letI := act'; IsModHom G iY)
    (hcompat : q' ≫ iQ = iY ≫ q) (hq'left : q'.left = q.left ∣_ O) :
    affineGoodQuotient G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))
      (Over.mk (O.ι ≫ Q.hom)) act' q' hq' := by
  classical
  letI : ModObj G Y := act
  letI : ModObj G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)) := act'
  have hinv : (γ[G, Y]).left ≫ q.left = (snd G Y).left ≫ q.left := by
    have h := congrArg Over.Hom.left hq
    simpa using h
  have hinv' : (γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)]).left ≫ q'.left =
      (snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ≫ q'.left := by
    have h := congrArg Over.Hom.left hq'
    simpa using h
  haveI : IsAffineHom q.left := hgood.1
  have hq'aff : IsAffineHom q'.left := by
    rw [hq'left]
    refine ⟨fun O' hO' => ?_⟩
    rw [← (q.left ⁻¹ᵁ O).ι.isAffineOpen_iff_of_isOpenImmersion, image_morphismRestrict_preimage]
    exact (hO'.image_of_isOpenImmersion O.ι).preimage q.left
  -- Surjectivity of the restricted quotient map.
  have hsurj : Surjective q'.left := by
    rw [surjective_iff]
    intro y
    obtain ⟨x0, hx0⟩ := (surjective_iff q.left).mp hgood.2.1 y.val
    refine ⟨⟨x0, ?_⟩, ?_⟩
    · show q.left x0 ∈ (O : Set Q.left)
      rw [hx0]
      exact y.property
    · apply Subtype.ext
      rw [hq'left]
      have hval : ∀ x : (q.left ⁻¹ᵁ O).toScheme,
          ((q.left ∣_ O) x).val = q.left x.val := by
        intro x
        have h := congrFun (congrArg
          (fun φ : (q.left ⁻¹ᵁ O).toScheme ⟶ Q.left => ⇑φ)
          (morphismRestrict_ι q.left O)) x
        simpa using h
      exact (hval ⟨x0, by
        show q.left x0 ∈ (O : Set Q.left)
        rw [hx0]
        exact y.property⟩).trans hx0
  -- Sectionwise criterion for the restricted quotient.
  have hsecOrig : ∀ (O₀ : Q.left.Opens), Function.Injective (q.left.app O₀) ∧
      ∀ (s : Γ(Y.left, q.left ⁻¹ᵁ O₀)),
        ((γ[G, Y]).left.app (q.left ⁻¹ᵁ O₀)) s =
            ((snd G Y).left.appLE (q.left ⁻¹ᵁ O₀) _
              (le_of_eq (congrArg (fun h : (G ⊗ Y).left ⟶ Q.left => h ⁻¹ᵁ O₀) hinv))) s →
        ∃ t : Γ(Q.left, O₀), (q.left.app O₀) t = s :=
    affineGoodQuotient_sectionwise G Y Q q hinv hgood
  refine affineGoodQuotient_of_sectionwise G _ _ q' hinv' hq'aff hsurj ?_
  intro O'
  -- The corresponding open of `Q`.
  set O₀ : Q.left.Opens := O.ι ''ᵁ O' with hO₀def
  have happ : ∀ t : Γ((Over.mk (O.ι ≫ Q.hom)).left, O'),
      (q.left ∣_ O).app O' t =
        ((q.left ⁻¹ᵁ O).ι.appIso ((q.left ∣_ O) ⁻¹ᵁ O')).hom
          ((Y.left.presheaf.map
            (eqToHom (image_morphismRestrict_preimage q.left O O')).op)
            (q.left.app O₀ t)) := by
    intro t
    have h := congrFun (congrArg (fun φ : Γ((Over.mk (O.ι ≫ Q.hom)).left, O') ⟶
        Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, (q.left ∣_ O) ⁻¹ᵁ O') => ⇑φ)
      (morphismRestrict_app q.left O O')) t
    rw [Scheme.Opens.ι_appIso]
    exact h
  -- Whisker square for the inclusion `iY`: `(G ◁ iY).left` is a base change of `iY.left`.
  haveI : IsOpenImmersion iY.left := by rw [hiY]; infer_instance
  have hsqWh : IsPullback (G ◁ iY).left
      (snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left (snd G Y).left iY.left := by
    have ht : IsPullback (fst G Y).left (snd G Y).left G.hom Y.hom :=
      isPullback_overTensor G Y
    have hfst : (G ◁ iY).left ≫ (fst G Y).left =
        (fst G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left := by
      have h := congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_fst G iY)
      simpa using h
    have hsnd : (G ◁ iY).left ≫ (snd G Y).left =
        (snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ≫ iY.left := by
      have h := congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G iY)
      simpa using h
    have houter : IsPullback ((G ◁ iY).left ≫ (fst G Y).left)
        (snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left
        G.hom (iY.left ≫ Y.hom) := by
      rw [hfst, iY.w]
      exact isPullback_overTensor G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))
    exact (IsPullback.paste_horiz_iff ht hsnd).mp houter
  have hWhOI : IsOpenImmersion (G ◁ iY).left := by
    have h1 : (G ◁ iY).left = hsqWh.isoPullback.hom ≫ pullback.fst (snd G Y).left iY.left :=
      (IsPullback.isoPullback_hom_fst hsqWh).symm
    rw [h1]
    infer_instance
  have hWhRange : (G ◁ iY).left ''ᵁ
        (⊤ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens) =
      (snd G Y).left ⁻¹ᵁ (iY.left ''ᵁ
        (⊤ : (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens)) := by
    have h1 : (G ◁ iY).left = hsqWh.isoPullback.hom ≫ pullback.fst (snd G Y).left iY.left :=
      (IsPullback.isoPullback_hom_fst hsqWh).symm
    have hiso : hsqWh.isoPullback.hom ''ᵁ
        (⊤ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens) = ⊤ := by
      ext x
      constructor
      · intro _
        trivial
      · intro _
        obtain ⟨y, hy⟩ := (surjective_iff hsqWh.isoPullback.hom).mp inferInstance x
        exact ⟨y, trivial, hy⟩
    calc (G ◁ iY).left ''ᵁ
          (⊤ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens)
        = (hsqWh.isoPullback.hom ≫ pullback.fst (snd G Y).left iY.left) ''ᵁ
          (⊤ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens) := by
          ext x
          simp only [Scheme.Hom.coe_image, Set.mem_image, TopologicalSpace.Opens.mem_top,
            Set.mem_univ, true_and]
          constructor
          · rintro ⟨y, -, rfl⟩
            exact ⟨y, by simp, (congrFun (congrArg
              (fun φ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left ⟶ (G ⊗ Y).left => ⇑φ)
              h1) y).symm⟩
          · rintro ⟨y, -, rfl⟩
            exact ⟨y, by simp, congrFun (congrArg
              (fun φ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left ⟶ (G ⊗ Y).left => ⇑φ)
              h1) y⟩
      _ = pullback.fst (snd G Y).left iY.left ''ᵁ
          (hsqWh.isoPullback.hom ''ᵁ
            (⊤ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens)) := by
          ext x
          simp only [Scheme.Hom.coe_image, Set.mem_image, TopologicalSpace.Opens.mem_top,
            Set.mem_univ, true_and, Scheme.Hom.comp_apply]
          constructor
          · rintro ⟨y, -, rfl⟩
            exact ⟨hsqWh.isoPullback.hom y, ⟨y, by simp, rfl⟩, rfl⟩
          · rintro ⟨z, hz, rfl⟩
            obtain ⟨y, -, rfl⟩ := hz
            exact ⟨y, by simp, rfl⟩
      _ = pullback.fst (snd G Y).left iY.left ''ᵁ
          (⊤ : (pullback (snd G Y).left iY.left).Opens) := by rw [hiso]
      _ = (pullback.fst (snd G Y).left iY.left).opensRange :=
          Scheme.Hom.image_top_eq_opensRange _
      _ = (snd G Y).left ⁻¹ᵁ (iY.left).opensRange :=
          Scheme.Hom.opensRange_pullbackFst iY.left (snd G Y).left
      _ = (snd G Y).left ⁻¹ᵁ (iY.left ''ᵁ
          (⊤ : (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens)) := by
          rw [← Scheme.Hom.image_top_eq_opensRange]
  refine ⟨?_, ?_⟩
  · -- Injectivity on sections.
    intro t1 t2 h
    rw [hq'left, happ t1, happ t2] at h
    have hinjmap : Function.Injective
        ⇑(Y.left.presheaf.map
          (eqToHom (image_morphismRestrict_preimage q.left O O')).op) :=
      (Iff.mp (CategoryTheory.ConcreteCategory.isIso_iff_bijective _) inferInstance).1
    have hinjapp : Function.Injective
        ⇑((q.left ⁻¹ᵁ O).ι.appIso ((q.left ∣_ O) ⁻¹ᵁ O')).hom :=
      (Iff.mp (CategoryTheory.ConcreteCategory.isIso_iff_bijective _) inferInstance).1
    exact (hsecOrig O₀).1 ((hinjapp.comp hinjmap) h)
  · -- Invariant sections come from the base.
    intro s' hs'
    haveI : IsModHom G iY := hmod
    have hfacS : (γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)]).left ≫ iY.left =
        (G ◁ iY).left ≫ (γ[G, Y]).left := by
      have h : γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)] ≫ iY =
          (G ◁ iY) ≫ γ[G, Y] := IsModHom.smul_hom
      exact congrArg Over.Hom.left h
    have hW'eq : iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀) = q'.left ⁻¹ᵁ O' := by
      rw [hiY]
      calc (q.left ⁻¹ᵁ O).ι ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)
          = ((q.left ⁻¹ᵁ O).ι ≫ q.left) ⁻¹ᵁ O₀ := (Scheme.Hom.comp_preimage _ _ _).symm
        _ = ((q.left ∣_ O) ≫ O.ι) ⁻¹ᵁ O₀ := by rw [morphismRestrict_ι]
        _ = (q.left ∣_ O) ⁻¹ᵁ (O.ι ⁻¹ᵁ O₀) := Scheme.Hom.comp_preimage _ _ _
        _ = (q.left ∣_ O) ⁻¹ᵁ O' := by
            congr 1
            rw [hO₀def]
            exact Scheme.Hom.preimage_image_eq O.ι O'
        _ = q'.left ⁻¹ᵁ O' := congrArg (fun f => f ⁻¹ᵁ O') hq'left.symm
    have hOpenEq : (G ◁ iY).left ⁻¹ᵁ ((γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) =
        (γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O') := by
      calc (G ◁ iY).left ⁻¹ᵁ ((γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀))
          = ((G ◁ iY).left ≫ (γ[G, Y]).left) ⁻¹ᵁ (q.left ⁻¹ᵁ O₀) :=
            (Scheme.Hom.comp_preimage _ _ _).symm
        _ = ((γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)]).left ≫ iY.left) ⁻¹ᵁ
            (q.left ⁻¹ᵁ O₀) := by rw [hfacS]
        _ = (γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)]).left ⁻¹ᵁ
            (iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) := Scheme.Hom.comp_preimage _ _ _
        _ = (γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O') := by
            rw [hW'eq]
    have hImg : (q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O') = q.left ⁻¹ᵁ O₀ := by
      have h1 : q'.left ⁻¹ᵁ O' = (q.left ∣_ O) ⁻¹ᵁ O' :=
        congrArg (fun f => f ⁻¹ᵁ O') hq'left
      rw [h1]
      exact image_morphismRestrict_preimage q.left O O'
    have hVle : (γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀) ≤
        (G ◁ iY).left ''ᵁ
          (⊤ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens) := by
      rw [hWhRange]
      calc (γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)
          = ((γ[G, Y]).left ≫ q.left) ⁻¹ᵁ O₀ := (Scheme.Hom.comp_preimage _ _ _).symm
        _ = ((snd G Y).left ≫ q.left) ⁻¹ᵁ O₀ := by rw [hinv]
        _ = (snd G Y).left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀) := Scheme.Hom.comp_preimage _ _ _
        _ ≤ (snd G Y).left ⁻¹ᵁ (q.left ⁻¹ᵁ O) := by
            intro x hx
            have hx2 : q.left ((snd G Y).left x) ∈ (O₀ : Set Q.left) := hx
            have hx3 : q.left ((snd G Y).left x) ∈ (O : Set Q.left) :=
              Scheme.Opens.ι_image_le O O' hx2
            exact hx3
        _ = (snd G Y).left ⁻¹ᵁ (iY.left ''ᵁ
            (⊤ : (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens)) := by
            congr 1
            calc q.left ⁻¹ᵁ O = (q.left ⁻¹ᵁ O).ι ''ᵁ
                  (⊤ : (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens) :=
                (Scheme.Opens.ι_image_top _).symm
              _ = iY.left ''ᵁ
                  (⊤ : (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens) := by
                  ext x
                  simp only [Scheme.Hom.coe_image, Set.mem_image,
                    TopologicalSpace.Opens.mem_top, Set.mem_univ, true_and]
                  constructor
                  · rintro ⟨y, -, rfl⟩
                    exact ⟨y, by simp, by rw [hiY]⟩
                  · rintro ⟨y, -, rfl⟩
                    exact ⟨y, by simp, by rw [hiY]⟩
    have hVeq : (γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀) =
        (G ◁ iY).left ''ᵁ
          ((γ[G, Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O')) := by
      have hrange : (G ◁ iY).left.opensRange =
          (G ◁ iY).left ''ᵁ
            (⊤ : (G ⊗ Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.Opens) := by
        ext x
        simp [Scheme.Hom.opensRange]
      rw [← hOpenEq, Scheme.Hom.image_preimage_eq_opensRange_inf, hrange,
        inf_eq_right.mpr hVle]
    -- The section `s` of `Y` over `q ⁻¹ᵁ O₀` corresponding to `s'`.
    set s : Γ(Y.left, q.left ⁻¹ᵁ O₀) :=
      Y.left.presheaf.map (eqToHom hImg.symm).op
        (((q.left ⁻¹ᵁ O).ι.appIso (q'.left ⁻¹ᵁ O')).inv s') with hsdef
    have hWhsndS : (G ◁ iY).left ≫ (snd G Y).left = (snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ≫ iY.left := by
      have h := congrArg Over.Hom.left (CartesianMonoidalCategory.whiskerLeft_snd G iY)
      simpa using h
    have hVeq' : ((γ[G, Y]).left ≫ q.left) ⁻¹ᵁ O₀ =
        (G ◁ iY).left ''ᵁ ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O')) :=
      (Scheme.Hom.comp_preimage _ _ _).trans hVeq
    have hι'' : (q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O') =
        iY.left ''ᵁ (q'.left ⁻¹ᵁ O') := by
      ext x
      simp only [Scheme.Hom.coe_image, Set.mem_image, TopologicalSpace.Opens.mem_top,
        Set.mem_univ, true_and]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rw [hiY]⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y, hy, by rw [hiY]⟩
    have hiYapp : iY.left.app (q.left ⁻¹ᵁ O₀) s =
        (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.presheaf.map (eqToHom hW'eq).op s' := by
      calc iY.left.app (q.left ⁻¹ᵁ O₀) s
          = iY.left.appLE (q.left ⁻¹ᵁ O₀) (iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) le_rfl s :=
            congrFun (congrArg (fun φ : Γ(Y.left, q.left ⁻¹ᵁ O₀) ⟶
              Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) => ⇑φ)
              (Scheme.Hom.app_eq_appLE iY.left)) s
        _ = iY.left.appLE ((q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O'))
              (iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀))
              (le_of_eq (congrArg (fun U => iY.left ⁻¹ᵁ U) hImg.symm))
              (((q.left ⁻¹ᵁ O).ι.appIso (q'.left ⁻¹ᵁ O')).inv s') := by
            have h := congrFun (congrArg (fun φ : Γ(Y.left, q.left ⁻¹ᵁ O₀) ⟶
              Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) => ⇑φ)
              (Scheme.Hom.map_appLE (e := le_of_eq (congrArg (fun U => iY.left ⁻¹ᵁ U) hImg.symm))
                (i := (eqToHom hImg).op))) s
            have hmap : Y.left.presheaf.map (eqToHom hImg).op
                (Y.left.presheaf.map (eqToHom hImg.symm).op
                  (((q.left ⁻¹ᵁ O).ι.appIso (q'.left ⁻¹ᵁ O')).inv s')) =
                ((q.left ⁻¹ᵁ O).ι.appIso (q'.left ⁻¹ᵁ O')).inv s' := by
              simp only [← CategoryTheory.ConcreteCategory.comp_apply,
                ← CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_trans,
                CategoryTheory.Category.assoc, ← CategoryTheory.op_comp]
              rw [show (eqToHom _ :
                  ((q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O')) ⟶
                    ((q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O'))) = 𝟙 _ from
                Subsingleton.elim _ _]
              simp
              congr 1
            rw [hsdef] at h ⊢
            rw [← h]
            simp only [CategoryTheory.ConcreteCategory.comp_apply]
            rw [hmap]
        _ = (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.presheaf.map
              (homOfLE (le_of_eq hW'eq)).op s' := by
            have e₁ : (iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) ≤
                (q.left ⁻¹ᵁ O).ι ⁻¹ᵁ ((q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O')) := by
              rw [Scheme.Hom.preimage_image_eq]
              exact le_of_eq hW'eq
            have h2 := congrFun (congrArg (fun φ : Γ(Y.left, (q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O')) ⟶
                Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) => ⇑φ)
              (Scheme.Hom.congr_appLE _ hiY.symm ((q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O'))
                (iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) e₁
                (le_of_eq (congrArg (fun U => iY.left ⁻¹ᵁ U) hImg.symm))))
              (((q.left ⁻¹ᵁ O).ι.appIso (q'.left ⁻¹ᵁ O')).inv s')
            have h3 := congrFun (congrArg (fun φ : Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, q'.left ⁻¹ᵁ O') ⟶
                Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) => ⇑φ)
              (Scheme.Hom.appIso_inv_appLE (q.left ⁻¹ᵁ O).ι e₁)) s'
            exact h2.symm.trans h3
        _ = (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.presheaf.map (eqToHom hW'eq).op s' :=
            congrArg (fun ψ : (iY.left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀)) ⟶ (q'.left ⁻¹ᵁ O') =>
              (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.presheaf.map ψ.op s')
              (Subsingleton.elim _ _)
    have hA : ((G ◁ iY).left.appIso ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O'))).hom
        ((G ⊗ Y).left.presheaf.map (eqToHom hVeq.symm).op ((γ[G, Y]).left.app (q.left ⁻¹ᵁ O₀) s)) =
        (γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left.app (q'.left ⁻¹ᵁ O') s' := by
      rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.app_eq_appLE]
      exact whiskerLeft_appLE_transfer G iY (γ[G, Y]).left
        (γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left hfacS.symm
        (q.left ⁻¹ᵁ O₀) (q'.left ⁻¹ᵁ O') hW'eq
        ((γ[G, Y]).left ⁻¹ᵁ (q.left ⁻¹ᵁ O₀))
        ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O'))
        hVeq.symm le_rfl le_rfl s s' hiYapp
    have hB : ((G ◁ iY).left.appIso ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O'))).hom
        ((G ⊗ Y).left.presheaf.map (eqToHom hVeq'.symm).op
          ((snd G Y).left.appLE (q.left ⁻¹ᵁ O₀) (((γ[G, Y]).left ≫ q.left) ⁻¹ᵁ O₀) (le_of_eq (congrArg (fun h : (G ⊗ Y).left ⟶ Q.left => h ⁻¹ᵁ O₀) hinv)) s)) =
        (snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left.appLE (q'.left ⁻¹ᵁ O') (((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ≫ q'.left) ⁻¹ᵁ O') (le_of_eq (congrArg (fun h : (G ⊗ (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ⟶ (Over.mk (O.ι ≫ Q.hom)).left => h ⁻¹ᵁ O') hinv')) s' := by
      have hB0 := whiskerLeft_appLE_transfer G iY (snd G Y).left
        (snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left hWhsndS
        (q.left ⁻¹ᵁ O₀) (q'.left ⁻¹ᵁ O') hW'eq
        (((γ[G, Y]).left ≫ q.left) ⁻¹ᵁ O₀)
        (((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ≫ q'.left) ⁻¹ᵁ O')
        hVeq'.symm
        (le_of_eq ((congrArg (fun h : (G ⊗ Y).left ⟶ Q.left => h ⁻¹ᵁ O₀) hinv).trans
          (Scheme.Hom.comp_preimage _ _ _)))
        (le_of_eq ((congrArg
          (fun h : (G ⊗ (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ⟶
            (Over.mk (O.ι ≫ Q.hom)).left => h ⁻¹ᵁ O') hinv').trans
          (Scheme.Hom.comp_preimage _ _ _)))
        s s' hiYapp
      exact hB0
    have hu : (G ⊗ Y).left.presheaf.map (eqToHom hVeq.symm).op
        ((γ[G, Y]).left.app (q.left ⁻¹ᵁ O₀) s) =
        ((G ◁ iY).left.appIso ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O'))).inv
          ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left.app (q'.left ⁻¹ᵁ O') s') :=
      (Iff.mp (CategoryTheory.ConcreteCategory.isIso_iff_bijective _)
        inferInstance).1 (hA.trans (CategoryTheory.Iso.inv_hom_id_apply _ _).symm)
    have stepA : ((G ⊗ (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left.presheaf.map
          (eqToHom (Scheme.Hom.comp_preimage _ _ _).symm).op
          ((snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left.appLE (q'.left ⁻¹ᵁ O') (((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ≫ q'.left) ⁻¹ᵁ O') (le_of_eq (congrArg (fun h : (G ⊗ (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ⟶ (Over.mk (O.ι ≫ Q.hom)).left => h ⁻¹ᵁ O') hinv')) s')) =
        ((snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left.appLE (q'.left ⁻¹ᵁ O')
          ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O'))
          (le_of_eq ((Scheme.Hom.comp_preimage _ _ _).symm.trans (congrArg (fun h : (G ⊗ (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ⟶ (Over.mk (O.ι ≫ Q.hom)).left => h ⁻¹ᵁ O') hinv'))) s') := by
      rw [CategoryTheory.eqToHom_op, CategoryTheory.eqToHom_map]
      exact eq_of_heq (TauCeti.eqToHom_apply_heq _ _)
    have hu' : (G ⊗ Y).left.presheaf.map (eqToHom hVeq'.symm).op
        ((snd G Y).left.appLE (q.left ⁻¹ᵁ O₀) (((γ[G, Y]).left ≫ q.left) ⁻¹ᵁ O₀) (le_of_eq (congrArg (fun h : (G ⊗ Y).left ⟶ Q.left => h ⁻¹ᵁ O₀) hinv)) s) =
        ((G ◁ iY).left.appIso ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O'))).inv
          ((G ⊗ (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left.presheaf.map
            (eqToHom (Scheme.Hom.comp_preimage _ _ _).symm).op
            ((snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left.appLE (q'.left ⁻¹ᵁ O') (((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ≫ q'.left) ⁻¹ᵁ O') (le_of_eq (congrArg (fun h : (G ⊗ (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))).left ⟶ (Over.mk (O.ι ≫ Q.hom)).left => h ⁻¹ᵁ O') hinv')) s')) := by
      apply (Iff.mp (CategoryTheory.ConcreteCategory.isIso_iff_bijective
          (((G ◁ iY).left.appIso ((γ[G, (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))]).left ⁻¹ᵁ (q'.left ⁻¹ᵁ O'))).hom))
        inferInstance).1
      rw [hB, stepA]
      exact (CategoryTheory.Iso.inv_hom_id_apply _ _).symm
    have hs : ((γ[G, Y]).left.app (q.left ⁻¹ᵁ O₀)) s =
        ((snd G Y).left.appLE (q.left ⁻¹ᵁ O₀) _
          (le_of_eq (congrArg (fun h : (G ⊗ Y).left ⟶ Q.left => h ⁻¹ᵁ O₀) hinv))) s := by
      have hmapInj : Function.Injective
          ⇑((G ⊗ Y).left.presheaf.map (eqToHom hVeq'.symm).op) :=
        (Iff.mp (CategoryTheory.ConcreteCategory.isIso_iff_bijective _) inferInstance).1
      apply hmapInj
      rw [hu']
      convert hu using 1
      · congr 1
      · congr 1
        rw [hs', CategoryTheory.eqToHom_op, CategoryTheory.eqToHom_map]
        exact eq_of_heq (TauCeti.eqToHom_apply_heq _ _)
    obtain ⟨t, ht⟩ := (hsecOrig O₀).2 s hs
    refine ⟨t, ?_⟩
    have e : q'.left ⁻¹ᵁ O' = (q.left ∣_ O) ⁻¹ᵁ O' :=
      congrArg (fun f => f ⁻¹ᵁ O') hq'left
    have happ2 : (q.left ∣_ O).app O' t =
        (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.presheaf.map (eqToHom e.symm).op s' := by
      have hnatEq := Scheme.Hom.appIso_hom_naturality (f := (q.left ⁻¹ᵁ O).ι)
        (U := q'.left ⁻¹ᵁ O') (V := (q.left ∣_ O) ⁻¹ᵁ O') (i := (eqToHom e.symm).op)
      have hnat := congrFun (congrArg
        (fun φ : Γ(Y.left, (q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O')) ⟶
          Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, (q.left ∣_ O) ⁻¹ᵁ O') => ⇑φ)
        hnatEq) (((q.left ⁻¹ᵁ O).ι.appIso (q'.left ⁻¹ᵁ O')).inv s')
      rw [happ t, ht, hsdef]
      simp only [← CategoryTheory.ConcreteCategory.comp_apply,
        ← CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_trans,
        CategoryTheory.Category.assoc, ← CategoryTheory.op_comp]
      rw [show (eqToHom _ :
          (q.left ⁻¹ᵁ O).ι ''ᵁ ((q.left ∣_ O) ⁻¹ᵁ O') ⟶
            (q.left ⁻¹ᵁ O).ι ''ᵁ (q'.left ⁻¹ᵁ O')) =
          (Scheme.Hom.opensFunctor (q.left ⁻¹ᵁ O).ι).map (eqToHom e.symm)
        from Subsingleton.elim _ _]
      exact hnat.trans (congrArg
        (⇑((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.presheaf.map (eqToHom e.symm).op))
        (CategoryTheory.Iso.inv_hom_id_apply _ s'))
    have hcong := congrFun (congrArg
      (fun φ : Γ((Over.mk (O.ι ≫ Q.hom)).left, O') ⟶
        Γ((Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left, q'.left ⁻¹ᵁ O') => ⇑φ)
      (Scheme.Hom.congr_app hq'left O')) t
    have h2 : q'.left.app O' t =
        (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)).left.presheaf.map (eqToHom e).op
          ((q.left ∣_ O).app O' t) := hcong
    rw [h2, happ2]
    simp only [← CategoryTheory.ConcreteCategory.comp_apply,
      ← CategoryTheory.Functor.map_comp]
    have hcomp : ((eqToHom e.symm).op ≫ (eqToHom e).op :
        Opposite.op (q'.left ⁻¹ᵁ O') ⟶ Opposite.op (q'.left ⁻¹ᵁ O')) =
        𝟙 (Opposite.op (q'.left ⁻¹ᵁ O')) := Subsingleton.elim _ _
    rw [hcomp]
    simp only [CategoryTheory.Functor.map_id]
    rfl

/-- An affine good quotient restricts to a saturated affine open `O` of the quotient. -/
theorem affineGoodQuotient_restrict_preimage {S : Scheme.{u}} (G : Over S) [GrpObj G]
    (Y Q : Over S) (act : ModObj G Y) (q : Y ⟶ Q)
    (hq : act.smul ≫ q = snd G Y ≫ q)
    (hgood : affineGoodQuotient G Y Q act q hq) (O : Q.left.Opens)
    (hO : IsAffineOpen O)
    (act' : ModObj G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)))
    (iY : Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom) ⟶ Y) (hiY : iY.left = (q.left ⁻¹ᵁ O).ι)
    (iQ : Over.mk (O.ι ≫ Q.hom) ⟶ Q) (hiQ : iQ.left = O.ι)
    (q' : Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom) ⟶ Over.mk (O.ι ≫ Q.hom))
    (hq' : act'.smul ≫ q' =
      snd G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom)) ≫ q')
    (hmod : letI := act'; IsModHom G iY)
    (hcompat : q' ≫ iQ = iY ≫ q) (hq'left : q'.left = q.left ∣_ O) :
    affineGoodQuotient G (Over.mk ((q.left ⁻¹ᵁ O).ι ≫ Y.hom))
      (Over.mk (O.ι ≫ Q.hom)) act' q' hq' := by
  exact affineGoodQuotient_restrict_open G Y Q act q hq hgood O act' iY hiY iQ hiQ q' hq' hmod
    hcompat hq'left

end HodgeAtoms
