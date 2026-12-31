module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks
import Mathlib.CategoryTheory.Sites.Sheaf
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For an `n`-marked prestable curve family `C` over `T`, there is an open algebraic subspace
`j : H ⟶ C.space.left.obj` whose pullback along an étale cover of `T` is the smooth locus of a
pointed prestable scheme model, and for every `m : ℕ` every open subpresheaf of the `m`-fold fibre
power of `H` over `T` is an algebraic space smooth of relative dimension `m` and locally of finite
presentation over `T` on some étale presentation. -/
@[blueprint "marked_curve_smooth_locus"]
theorem markedCurveSmoothLocus {T : Scheme.{u}} {n : ℕ} (C : MarkedCurveFamily T n) :
    ∃ (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj),
      IsAlgebraicSpace H ∧ (@IsOpenImmersion).presheaf j ∧
      (∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T, ∀ i : 𝒰.I₀,
        ∃ (P : PointedPrestableFamily (𝒰.X i) n)
          (a : yoneda.obj P.total ⟶ C.space.left.obj)
          (b : yoneda.obj (↑P.toBase.smoothLocus : Scheme.{u}) ⟶ H),
          IsPullback a (yoneda.map P.toBase) C.space.hom.hom (yoneda.map (𝒰.f i)) ∧
          IsPullback b (yoneda.map P.toBase.smoothLocus.ι) j a ∧
          ∀ r : Fin n, yoneda.map (P.marking r) ≫ a = yoneda.map (𝒰.f i) ≫ (C.marking r).hom) ∧
      ∀ (m : ℕ),
        let smoothCurve := Over.mk (j ≫ C.space.hom.hom)
        let factors := fun _ : Fin m => smoothCurve
        let power := ∏ᶜ factors
        IsAlgebraicSpace power.left ∧
        (∃ (E U : Scheme.{u}) (q : E ⟶ U) (u : U ⟶ T) (a : yoneda.obj E ⟶ power.left),
          LocallyOfFiniteType q ∧ Etale u ∧ Surjective u ∧ EtaleAtlas a ∧
          IsPullback a (yoneda.map q) power.hom (yoneda.map u)) ∧
        ∀ (G : SchemePresheaf.{u}) (k : G ⟶ power.left),
          (@IsOpenImmersion).presheaf k →
          IsAlgebraicSpace G ∧
          HoldsViaSome (@SmoothOfRelativeDimension m) (k ≫ power.hom) ∧
          HoldsViaSome @LocallyOfFinitePresentation (k ≫ power.hom) := by
  classical
  have yonedaEquiv_map_comp : ∀ {F : SchemePresheaf.{u}} {X Y : Scheme.{u}}
      (g : Y ⟶ X) (u : yoneda.obj X ⟶ F),
      yonedaEquiv (yoneda.map g ≫ u) = F.map g.op (yonedaEquiv u) := fun {F X Y} g u => by
    have h := ConcreteCategory.congr_hom (u.naturality g.op) (𝟙 X)
    simpa [yonedaEquiv] using h
  let pT : C.space.left.obj ⟶ yoneda.obj T := C.space.hom.hom
  -- Step 1: General helper — an open immersion of presheaves into an algebraic space is an
  -- algebraic space, and any étale presentation pulls back to an open subscheme presentation.
  have openPresheaf_algSpace :
      ∀ {F G : SchemePresheaf.{u}} (hF : IsAlgebraicSpace F) (j : G ⟶ F),
        (@IsOpenImmersion).presheaf j →
        IsAlgebraicSpace G ∧
        ∀ (π : EtalePresentation F),
          ∃ (E₀ : Scheme.{u}) (ι : E₀ ⟶ π.U) (a₀ : yoneda.obj E₀ ⟶ G),
            IsOpenImmersion ι ∧ EtaleAtlas a₀ ∧ a₀ ≫ j = yoneda.map ι ≫ π.a := by
    intro F G hF j hj
    have hMono : Mono j := by
      refine ⟨fun {Z} f₁ f₂ hf => ?_⟩
      ext X s
      let s₁ : yoneda.obj X.unop ⟶ G := yonedaEquiv.symm (f₁.app X s)
      let s₂ : yoneda.obj X.unop ⟶ G := yonedaEquiv.symm (f₂.app X s)
      have hsq : s₁ ≫ j = s₂ ≫ j := by
        apply yonedaEquiv.injective
        simpa [s₁, s₂, yonedaEquiv] using ConcreteCategory.congr_hom (NatTrans.congr_app hf X) s
      obtain ⟨W, w, fW, hpb⟩ := hj.1 (s₁ ≫ j)
      have hwOpen : IsOpenImmersion w := hj.2 (s₁ ≫ j) fW w hpb
      have : Mono (yoneda.map w) := inferInstance
      let l₁ : yoneda.obj X.unop ⟶ yoneda.obj W := hpb.lift s₁ (𝟙 _) (by simp)
      let l₂ : yoneda.obj X.unop ⟶ yoneda.obj W := hpb.lift s₂ (𝟙 _) (by simp [hsq])
      have hl : l₁ = l₂ := by
        rw [← cancel_mono (yoneda.map w)]
        exact (hpb.lift_snd _ _ _).trans (hpb.lift_snd _ _ _).symm
      have hs12 : s₁ = s₂ := by
        calc s₁ = l₁ ≫ fW := (hpb.lift_fst _ _ _).symm
          _ = l₂ ≫ fW := congrArg (· ≫ fW) hl
          _ = s₂ := hpb.lift_fst _ _ _
      exact yonedaEquiv.symm.injective hs12
    have hPullAtlas : ∀ (π : EtalePresentation F),
        ∃ (E₀ : Scheme.{u}) (ι : E₀ ⟶ π.U) (a₀ : yoneda.obj E₀ ⟶ G),
          IsOpenImmersion ι ∧ EtaleAtlas a₀ ∧ a₀ ≫ j = yoneda.map ι ≫ π.a := by
      intro π
      obtain ⟨E₀, ι, a₀, hpbE⟩ := hj.1 π.a
      have hιOpen : IsOpenImmersion ι := hj.2 π.a a₀ ι hpbE
      have hpb_a₀ : ∀ {V : Scheme.{u}} (q : yoneda.obj V ⟶ G),
          ∃ (W : Scheme.{u}) (w : W ⟶ V) (wE : yoneda.obj W ⟶ yoneda.obj E₀),
            IsPullback wE (yoneda.map w) a₀ q ∧ Etale w ∧ Surjective w := by
        intro V q
        obtain ⟨W, w, wU, hpbW⟩ := π.isEtaleAtlas.etale.1 (q ≫ j)
        have hwEt : Etale w := π.isEtaleAtlas.etale.2 (q ≫ j) wU w hpbW
        have hwSurj : Surjective w := π.isEtaleAtlas.surjective.2 (q ≫ j) wU w hpbW
        let wE : yoneda.obj W ⟶ yoneda.obj E₀ :=
          hpbE.lift (yoneda.map w ≫ q) wU (by rw [Category.assoc]; exact hpbW.w.symm)
        have hpb_left : IsPullback wE (yoneda.map w) a₀ q := by
          refine IsPullback.of_isLimit
            (PullbackCone.isLimitAux' (PullbackCone.mk wE (yoneda.map w) (hpbE.lift_fst _ _ _))
              fun s => ?_)
          have hsq' : (s.fst ≫ yoneda.map ι) ≫ π.a = s.snd ≫ (q ≫ j) := by
            rw [Category.assoc, ← hpbE.w, ← Category.assoc, s.condition, Category.assoc]
          let l : s.pt ⟶ yoneda.obj W := hpbW.lift (s.fst ≫ yoneda.map ι) s.snd hsq'
          have hl_fst : l ≫ wE = s.fst := by
            apply hpbE.hom_ext
            · rw [Category.assoc, hpbE.lift_fst, ← Category.assoc, hpbW.lift_snd, s.condition]
            · rw [Category.assoc, hpbE.lift_snd, hpbW.lift_fst]
          refine ⟨l, hl_fst, hpbW.lift_snd _ _ _, fun {m} hm₁ hm₂ => ?_⟩
          apply hpbW.hom_ext
          · dsimp only [PullbackCone.mk_fst] at hm₁
            have h1 : m ≫ wU = s.fst ≫ yoneda.map ι := by
              have hwE_snd : wE ≫ yoneda.map ι = wU := hpbE.lift_snd _ _ _
              calc m ≫ wU = m ≫ wE ≫ yoneda.map ι := by rw [hwE_snd]
                _ = (m ≫ wE) ≫ yoneda.map ι := (Category.assoc _ _ _).symm
                _ = s.fst ≫ yoneda.map ι := by rw [hm₁]
            exact h1.trans (hpbW.lift_fst _ _ _).symm
          · exact hm₂.trans (hpbW.lift_snd _ _ _).symm
        exact ⟨W, w, wE, hpb_left, hwEt, hwSurj⟩
      have ha₀_rep : yoneda.relativelyRepresentable a₀ := fun V q => by
        obtain ⟨W, w, wE, hpb, _, _⟩ := hpb_a₀ q
        exact ⟨W, w, wE, hpb⟩
      have ha₀_et : EtaleAtlas a₀ := by
        refine EtaleAtlas.of_snd ha₀_rep (fun {V} q => ?_) (fun {V} q => ?_)
        · obtain ⟨W', w', wE', hpb', hwEt', _⟩ := hpb_a₀ q
          let eS : ha₀_rep.pullback q ≅ W' :=
            yoneda.preimageIso ((ha₀_rep.isPullback q).isoIsPullback _ _ hpb')
          have hcomm : eS.hom ≫ w' = ha₀_rep.snd q := by
            apply Functor.map_injective yoneda
            rw [Functor.map_comp]
            change yoneda.map (yoneda.preimage _) ≫ yoneda.map w' = _
            rw [yoneda.map_preimage]
            exact (ha₀_rep.isPullback q).isoIsPullback_hom_snd _ _ hpb'
          rw [← hcomm]
          exact inferInstance
        · obtain ⟨W', w', wE', hpb', _, hwSurj'⟩ := hpb_a₀ q
          let eS : ha₀_rep.pullback q ≅ W' :=
            yoneda.preimageIso ((ha₀_rep.isPullback q).isoIsPullback _ _ hpb')
          have hcomm : eS.hom ≫ w' = ha₀_rep.snd q := by
            apply Functor.map_injective yoneda
            rw [Functor.map_comp]
            change yoneda.map (yoneda.preimage _) ≫ yoneda.map w' = _
            rw [yoneda.map_preimage]
            exact (ha₀_rep.isPullback q).isoIsPullback_hom_snd _ _ hpb'
          rw [← hcomm]
          exact inferInstance
      exact ⟨E₀, ι, a₀, hιOpen, ha₀_et, hpbE.w⟩
    have hSheaf : Presheaf.IsSheaf Scheme.fppfTopology G := by
      rw [isSheaf_iff_isSheaf_of_type]
      intro V R hR sf hsf
      let sfF : Presieve.FamilyOfElements F R.arrows := fun Y g hg => j.app (op Y) (sf g hg)
      have hsfF : sfF.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm => by
        simpa [sfF] using congrArg (j.app (op Z)) (hsf g₁ g₂ h₁ h₂ hcomm)
      obtain ⟨r, hr, hruniq⟩ :=
        ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology F).1 hF.isSheaf) R hR sfF hsfF
      let rHom : yoneda.obj V ⟶ F := yonedaEquiv.symm r
      obtain ⟨W, w, fW, hpbW⟩ := hj.1 rHom
      have hwOpen : IsOpenImmersion w := hj.2 rHom fW w hpbW
      have hwSurj : Function.Surjective w.base := by
        intro v
        obtain ⟨Y, g, hg, y, rfl⟩ := Scheme.exists_mem_range_of_mem_fppfTopology hR v
        let sfHom : yoneda.obj Y ⟶ G := yonedaEquiv.symm (sf g hg)
        have hcomm : sfHom ≫ j = yoneda.map g ≫ rHom := by
          apply yonedaEquiv.injective
          have h1 : yonedaEquiv (sfHom ≫ j) = j.app (op Y) (sf g hg) := by
            simp [sfHom, yonedaEquiv]
          have h2 : yonedaEquiv (yoneda.map g ≫ rHom) = F.map g.op r := by
            rw [yonedaEquiv_map_comp]
            simp [rHom]
          rw [h1, h2]
          exact (hr g hg).symm
        let l : Y ⟶ W := yoneda.preimage (hpbW.lift sfHom (yoneda.map g) hcomm)
        have hlw : l ≫ w = g := by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp, yoneda.map_preimage]
          exact hpbW.lift_snd _ _ _
        exact ⟨l y, by rw [← Scheme.Hom.comp_apply, hlw]⟩
      have : IsIso w :=
        (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective w).mpr ⟨hwOpen, ⟨hwSurj⟩⟩
      let sHom : yoneda.obj V ⟶ G := yoneda.map (inv w) ≫ fW
      have hsj : sHom ≫ j = rHom := by
        rw [Category.assoc, hpbW.w, ← Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
          yoneda.map_id, Category.id_comp]
      refine ⟨yonedaEquiv sHom, fun Y g hg => ?_, fun t ht => ?_⟩
      · have hcomp : yonedaEquiv.symm (G.map g.op (yonedaEquiv sHom)) = yoneda.map g ≫ sHom := by
          apply yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          change G.map g.op (sHom.app (op V) (𝟙 V)) = sHom.app (op Y) (𝟙 Y ≫ g)
          rw [Category.id_comp]
          exact (ConcreteCategory.congr_hom (sHom.naturality g.op) (𝟙 V)).symm
        have heq : yonedaEquiv.symm (G.map g.op (yonedaEquiv sHom)) ≫ j =
            yonedaEquiv.symm (sf g hg) ≫ j := by
          apply yonedaEquiv.injective
          have h1 : yonedaEquiv (yonedaEquiv.symm (G.map g.op (yonedaEquiv sHom)) ≫ j) =
              F.map g.op r := by
            rw [hcomp, Category.assoc, hsj]
            simp [rHom, yonedaEquiv]
          have h2 : yonedaEquiv (yonedaEquiv.symm (sf g hg) ≫ j) = sfF g hg := by
            simp [sfF, yonedaEquiv]
          rw [h1, h2]
          exact hr g hg
        exact yonedaEquiv.symm.injective ((cancel_mono j).mp heq)
      · have htj : j.app (op V) t = r := hruniq (j.app (op V) t) fun Y g hg => by
          simpa [sfF] using congrArg (j.app (op Y)) (ht g hg)
        have h2 : yonedaEquiv.symm t ≫ j = sHom ≫ j := by
          rw [hsj]
          apply yonedaEquiv.injective
          simpa [rHom, yonedaEquiv] using htj
        have h3 : yonedaEquiv.symm t = sHom := (cancel_mono j).mp h2
        simpa using congrArg yonedaEquiv h3
    have hDiag : RepresentableDiagonal G := by
      rw [representableDiagonal_iff]
      intro V g W h
      obtain ⟨P, snd, fst, hpb⟩ := hF.representableDiagonal.relativelyRepresentable (g ≫ j) (h ≫ j)
      have hcomm : fst ≫ g = yoneda.map snd ≫ h := by
        rw [← cancel_mono j, Category.assoc, Category.assoc]
        exact hpb.w
      refine ⟨P, snd, fst, IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk fst (yoneda.map snd) hcomm) fun s => ?_)⟩
      have hsq : s.fst ≫ (g ≫ j) = s.snd ≫ (h ≫ j) := by
        rw [← Category.assoc, ← Category.assoc, s.condition]
      refine ⟨hpb.lift s.fst s.snd hsq, hpb.lift_fst _ _ _, hpb.lift_snd _ _ _,
        fun {m} hm₁ hm₂ => hpb.hom_ext (hm₁.trans (hpb.lift_fst _ _ _).symm)
          (hm₂.trans (hpb.lift_snd _ _ _).symm)⟩
    have hAtlas : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ G), EtaleAtlas a := by
      obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
      obtain ⟨E₀, _, a₀, _, ha₀, _⟩ := hPullAtlas ⟨U, a, ha⟩
      exact ⟨E₀, a₀, ha₀⟩
    exact ⟨⟨hSheaf, hDiag, hAtlas⟩, hPullAtlas⟩
  -- Step 2: Construct `H` and `j : H ⟶ C.space.left.obj` by descending `smoothLocus` along `𝒰`.
  obtain ⟨𝒰, h𝒰⟩ := C.etaleLocally
  let P_of : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n := fun i => (h𝒰 i).choose
  let e_of : ∀ i : 𝒰.I₀,
      Limits.pullback C.space.hom.hom (yoneda.map (𝒰.f i)) ≅
        yoneda.obj (P_of i).total :=
    fun i => (h𝒰 i).choose_spec.choose
  have he_of : ∀ i : 𝒰.I₀,
      (e_of i).hom ≫ yoneda.map (P_of i).toBase =
        pullback.snd C.space.hom.hom (yoneda.map (𝒰.f i)) :=
    fun i => (h𝒰 i).choose_spec.choose_spec.1
  have hm_of : ∀ i : 𝒰.I₀, ∀ r : Fin n,
      yoneda.map ((P_of i).marking r) ≫ (e_of i).inv ≫
          pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i)) =
        yoneda.map (𝒰.f i) ≫ (C.marking r).hom :=
    fun i => (h𝒰 i).choose_spec.choose_spec.2
  let a_of (i : 𝒰.I₀) : yoneda.obj (P_of i).total ⟶ C.space.left.obj :=
    (e_of i).inv ≫ pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i))
  have ha_pb (i : 𝒰.I₀) :
      IsPullback (a_of i) (yoneda.map (P_of i).toBase) pT (yoneda.map (𝒰.f i)) := by
    have h1 : IsPullback (e_of i).inv (yoneda.map (P_of i).toBase)
        (pullback.snd C.space.hom.hom (yoneda.map (𝒰.f i))) (𝟙 (yoneda.obj (𝒰.X i))) :=
      IsPullback.of_horiz_isIso ⟨by
        rw [Category.comp_id]
        exact (Iso.inv_comp_eq (e_of i)).2 (he_of i).symm⟩
    have h2 : IsPullback (pullback.fst C.space.hom.hom (yoneda.map (𝒰.f i)))
        (pullback.snd C.space.hom.hom (yoneda.map (𝒰.f i)))
        pT (yoneda.map (𝒰.f i)) :=
      IsPullback.of_hasPullback C.space.hom.hom (yoneda.map (𝒰.f i))
    have h12 := h1.paste_horiz h2
    rw [Category.id_comp] at h12
    exact h12
  -- Given `u : yoneda.obj V ⟶ C.space.left.obj`, lift its pullback to `(P_of i).total`.
  let baseOf {V : Scheme.{u}} (u : yoneda.obj V ⟶ C.space.left.obj) : V ⟶ T :=
    yoneda.preimage (u ≫ pT)
  have hbaseOf {V : Scheme.{u}} (u : yoneda.obj V ⟶ C.space.left.obj) :
      yoneda.map (baseOf u) = u ≫ pT :=
    yoneda.map_preimage _
  let liftChart {V : Scheme.{u}} (u : yoneda.obj V ⟶ C.space.left.obj) (i : 𝒰.I₀) :
      Limits.pullback (baseOf u) (𝒰.f i) ⟶ (P_of i).total :=
    yoneda.preimage ((ha_pb i).lift
      (yoneda.map (Limits.pullback.fst (baseOf u) (𝒰.f i)) ≫ u)
      (yoneda.map (Limits.pullback.snd (baseOf u) (𝒰.f i)))
      (by
        rw [Category.assoc, ← hbaseOf u, ← Functor.map_comp, ← Functor.map_comp,
          Limits.pullback.condition]))
  have hliftChart_a {V : Scheme.{u}} (u : yoneda.obj V ⟶ C.space.left.obj) (i : 𝒰.I₀) :
      yoneda.map (liftChart u i) ≫ a_of i =
        yoneda.map (Limits.pullback.fst (baseOf u) (𝒰.f i)) ≫ u := by
    dsimp only [liftChart]
    rw [yoneda.map_preimage, (ha_pb i).lift_fst]
  have hliftChart_base {V : Scheme.{u}} (u : yoneda.obj V ⟶ C.space.left.obj) (i : 𝒰.I₀) :
      liftChart u i ≫ (P_of i).toBase = Limits.pullback.snd (baseOf u) (𝒰.f i) := by
    apply Functor.map_injective yoneda
    rw [Functor.map_comp]
    dsimp only [liftChart]
    rw [yoneda.map_preimage, (ha_pb i).lift_snd]
  -- Smooth locus subfunctor `H` of `C.space.left.obj`.
  let HSub : Subfunctor C.space.left.obj :=
    { obj := fun V =>
        { s : C.space.left.obj.obj V |
          ∀ i : 𝒰.I₀, Set.range (liftChart (yonedaEquiv.symm s) i).base ⊆
            ((P_of i).toBase.smoothLocus : Set (P_of i).total) }
      map := fun {V W} g s hs i => by
        let uV := yonedaEquiv.symm s
        let uW := yonedaEquiv.symm (C.space.left.obj.map g s)
        have huW : uW = yoneda.map g.unop ≫ uV := by
          apply yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_map_comp, Equiv.apply_symm_apply,
            Quiver.Hom.op_unop]
        have hbaseW : baseOf uW = g.unop ≫ baseOf uV := by
          apply Functor.map_injective yoneda
          rw [hbaseOf, Functor.map_comp, hbaseOf, huW, Category.assoc]
        let pbMap : Limits.pullback (baseOf uW) (𝒰.f i) ⟶ Limits.pullback (baseOf uV) (𝒰.f i) :=
          Limits.pullback.lift
            (Limits.pullback.fst (baseOf uW) (𝒰.f i) ≫ g.unop)
            (Limits.pullback.snd (baseOf uW) (𝒰.f i))
            (by rw [Category.assoc, ← hbaseW, Limits.pullback.condition])
        have hcomp : liftChart uW i = pbMap ≫ liftChart uV i := by
          apply Functor.map_injective yoneda
          apply (ha_pb i).hom_ext
          · rw [hliftChart_a, Functor.map_comp, Category.assoc, hliftChart_a, ← Category.assoc,
              ← Functor.map_comp, Limits.pullback.lift_fst, Functor.map_comp, Category.assoc, ← huW]
          · rw [Functor.map_comp, Category.assoc, ← Functor.map_comp, hliftChart_base,
              ← Functor.map_comp, hliftChart_base]
            exact congrArg yoneda.map (Limits.pullback.lift_snd _ _ _).symm
        rintro _ ⟨x, rfl⟩
        rw [hcomp, Scheme.Hom.comp_apply]
        exact hs i ⟨pbMap x, rfl⟩ }
  -- Overlap invariance of `smoothLocus` on `𝒰.X i ×_T 𝒰.X k`.
  have hoverlap : ∀ (i k : 𝒰.I₀) {Z : Scheme.{u}}
      (fi : Z ⟶ (P_of i).total) (fk : Z ⟶ (P_of k).total),
      yoneda.map fi ≫ a_of i = yoneda.map fk ≫ a_of k →
      (fi : Z → (P_of i).total) ⁻¹' ((P_of i).toBase.smoothLocus : Set (P_of i).total) =
        (fk : Z → (P_of k).total) ⁻¹' ((P_of k).toBase.smoothLocus : Set (P_of k).total) := by
    intro i k Z fi fk hEq
    have hbase : (fi ≫ (P_of i).toBase) ≫ 𝒰.f i = (fk ≫ (P_of k).toBase) ≫ 𝒰.f k := by
      apply Functor.map_injective yoneda
      simp only [Functor.map_comp, Category.assoc]
      have hiw : yoneda.map (P_of i).toBase ≫ yoneda.map (𝒰.f i) =
          a_of i ≫ pT := (ha_pb i).w.symm
      have hkw : yoneda.map (P_of k).toBase ≫ yoneda.map (𝒰.f k) =
          a_of k ≫ pT := (ha_pb k).w.symm
      rw [hiw, hkw, ← Category.assoc (yoneda.map fi), ← Category.assoc (yoneda.map fk), hEq]
    let W := Limits.pullback (𝒰.f i) (𝒰.f k)
    let pi : W ⟶ 𝒰.X i := Limits.pullback.fst (𝒰.f i) (𝒰.f k)
    let pk : W ⟶ 𝒰.X k := Limits.pullback.snd (𝒰.f i) (𝒰.f k)
    let PiW := (P_of i).pullback pi
    let PkW := (P_of k).pullback pk
    let fst_i : PiW.total ⟶ (P_of i).total := Limits.pullback.fst (P_of i).toBase pi
    let fst_k : PkW.total ⟶ (P_of k).total := Limits.pullback.fst (P_of k).toBase pk
    have hpb_i : IsPullback (yoneda.map fst_i ≫ a_of i)
        (yoneda.map PiW.toBase) pT (yoneda.map (pi ≫ 𝒰.f i)) := by
      rw [Functor.map_comp]
      exact ((IsPullback.of_hasPullback (P_of i).toBase pi).map yoneda).paste_horiz (ha_pb i)
    have hpb_k : IsPullback (yoneda.map fst_k ≫ a_of k)
        (yoneda.map PkW.toBase) pT (yoneda.map (pi ≫ 𝒰.f i)) := by
      rw [Limits.pullback.condition, Functor.map_comp]
      exact ((IsPullback.of_hasPullback (P_of k).toBase pk).map yoneda).paste_horiz (ha_pb k)
    let isoW : PiW.total ≅ PkW.total :=
      yoneda.preimageIso (hpb_i.isoIsPullback _ _ hpb_k)
    have hisoW_base : isoW.hom ≫ PkW.toBase = PiW.toBase := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]
      change yoneda.map (yoneda.preimage _) ≫ yoneda.map PkW.toBase = _
      rw [yoneda.map_preimage]
      exact hpb_i.isoIsPullback_hom_snd _ _ hpb_k
    have hisoW_fst : yoneda.map isoW.hom ≫
        yoneda.map fst_k ≫ a_of k =
        yoneda.map fst_i ≫ a_of i := by
      change yoneda.map (yoneda.preimage _) ≫ _ = _
      rw [yoneda.map_preimage]
      exact hpb_i.isoIsPullback_hom_fst _ _ hpb_k
    have hsq_iso : IsPullback isoW.hom PiW.toBase PkW.toBase (𝟙 W) :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hisoW_base]⟩
    have hsm_iso : PiW.toBase.smoothLocus = isoW.hom ⁻¹ᵁ PkW.toBase.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback hsq_iso (Or.inl inferInstance)
    have hsm_i : PiW.toBase.smoothLocus =
        fst_i ⁻¹ᵁ (P_of i).toBase.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_hasPullback (P_of i).toBase pi) (Or.inl inferInstance)
    have hsm_k : PkW.toBase.smoothLocus =
        fst_k ⁻¹ᵁ (P_of k).toBase.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_hasPullback (P_of k).toBase pk) (Or.inl inferInstance)
    let hW : Z ⟶ W := Limits.pullback.lift (fi ≫ (P_of i).toBase) (fk ≫ (P_of k).toBase) hbase
    let fi' : Z ⟶ PiW.total :=
      Limits.pullback.lift fi hW (by rw [Limits.pullback.lift_fst])
    let fk' : Z ⟶ PkW.total :=
      Limits.pullback.lift fk hW (by rw [Limits.pullback.lift_snd])
    have hfi'_fst : fi' ≫ fst_i = fi := Limits.pullback.lift_fst _ _ _
    have hfk'_fst : fk' ≫ fst_k = fk := Limits.pullback.lift_fst _ _ _
    have hfi'_snd : fi' ≫ PiW.toBase = hW := Limits.pullback.lift_snd _ _ _
    have hfk'_snd : fk' ≫ PkW.toBase = hW := Limits.pullback.lift_snd _ _ _
    have hfk'_eq : fi' ≫ isoW.hom = fk' := by
      apply Functor.map_injective yoneda
      apply hpb_k.hom_ext
      · calc yoneda.map (fi' ≫ isoW.hom) ≫ yoneda.map fst_k ≫ a_of k
            = yoneda.map fi' ≫ yoneda.map isoW.hom ≫ yoneda.map fst_k ≫ a_of k := by
              rw [Functor.map_comp, Category.assoc]
          _ = yoneda.map fi' ≫ yoneda.map fst_i ≫ a_of i := by
              rw [hisoW_fst]
          _ = yoneda.map (fi' ≫ fst_i) ≫ a_of i := by
              rw [← Category.assoc, ← Functor.map_comp]
          _ = yoneda.map fi ≫ a_of i := by rw [hfi'_fst]
          _ = yoneda.map fk ≫ a_of k := hEq
          _ = yoneda.map (fk' ≫ fst_k) ≫ a_of k := by rw [hfk'_fst]
          _ = yoneda.map fk' ≫ yoneda.map fst_k ≫ a_of k := by
              rw [Functor.map_comp, Category.assoc]
      · rw [← Functor.map_comp, Category.assoc, hisoW_base, hfi'_snd, ← hfk'_snd, Functor.map_comp]
    ext z
    have h1 : fi z ∈ ((P_of i).toBase.smoothLocus : Set (P_of i).total) ↔
        fi' z ∈ (PiW.toBase.smoothLocus : Set PiW.total) := by
      have hpt : fst_i (fi' z) = fi z := by rw [← Scheme.Hom.comp_apply, hfi'_fst]
      rw [hsm_i]
      simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, hpt]
    have h2 : fk z ∈ ((P_of k).toBase.smoothLocus : Set (P_of k).total) ↔
        fk' z ∈ (PkW.toBase.smoothLocus : Set PkW.total) := by
      have hpt : fst_k (fk' z) = fk z := by rw [← Scheme.Hom.comp_apply, hfk'_fst]
      rw [hsm_k]
      simp only [SetLike.mem_coe, Scheme.Hom.mem_preimage, hpt]
    rw [Set.mem_preimage, Set.mem_preimage, h1, h2, hsm_iso, ← hfk'_eq]
    rfl
  -- Prove `(@IsOpenImmersion).presheaf HSub.ι`.
  have hOpenH : (@IsOpenImmersion).presheaf HSub.ι := by
    have hrep : ∀ {V : Scheme.{u}} (u : yoneda.obj V ⟶ C.space.left.obj),
        ∃ (U : V.Opens) (fU : yoneda.obj (U : Scheme.{u}) ⟶ HSub.toFunctor),
          IsPullback fU (yoneda.map U.ι) HSub.ι u := by
      intro V u
      let p (i : 𝒰.I₀) : Limits.pullback (baseOf u) (𝒰.f i) ⟶ V :=
        Limits.pullback.fst (baseOf u) (𝒰.f i)
      have hpEt (i : 𝒰.I₀) : Etale (p i) := by
        have : Etale (𝒰.f i) := 𝒰.map_prop i
        exact inferInstance
      let Ui (i : 𝒰.I₀) : Set (Limits.pullback (baseOf u) (𝒰.f i) : Scheme.{u}) :=
        (liftChart u i).base ⁻¹' ((P_of i).toBase.smoothLocus : Set (P_of i).total)
      have hUiOpen (i : 𝒰.I₀) : IsOpen (Ui i) :=
        (P_of i).toBase.smoothLocus.isOpen.preimage (liftChart u i).continuous
      let U : V.Opens :=
        ⟨⋃ i : 𝒰.I₀, (p i).base '' (Ui i),
          isOpen_iUnion fun i => by
            have := hpEt i
            exact (Scheme.Hom.isOpenMap (p i)) _ (hUiOpen i)⟩
      have hpreU (i : 𝒰.I₀) : (p i) ⁻¹' (U : Set V) = Ui i := by
        ext x
        constructor
        · intro hx
          simp only [Set.mem_preimage, U, TopologicalSpace.Opens.coe_mk,
            Set.mem_iUnion, Set.mem_image] at hx
          obtain ⟨k, y, hy, hxy⟩ := hx
          -- `p i x = p k y`, so `(x, y)` lifts to `Limits.pullback (p i) (p k)`.
          obtain ⟨z, hzx, hzy⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy.symm
          have hEq : yoneda.map (Limits.pullback.fst (p i) (p k) ≫ liftChart u i) ≫ a_of i =
              yoneda.map (Limits.pullback.snd (p i) (p k) ≫ liftChart u k) ≫ a_of k := by
            rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
              hliftChart_a, hliftChart_a, ← Category.assoc, ← Category.assoc,
              ← Functor.map_comp, ← Functor.map_comp, Limits.pullback.condition]
          have hOV := hoverlap i k _ _ hEq
          have hz_in : z ∈ (Limits.pullback.snd (p i) (p k) ≫ liftChart u k) ⁻¹'
              ((P_of k).toBase.smoothLocus : Set (P_of k).total) := by
            simpa [Ui, Scheme.Hom.comp_apply, hzy] using hy
          rw [← hOV] at hz_in
          simpa [Ui, Scheme.Hom.comp_apply, hzx] using hz_in
        · intro hx
          exact Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩
      have hfac_iff : ∀ {Z : Scheme.{u}} (g : Z ⟶ V),
          (yoneda.map g ≫ u).app (op Z) (𝟙 Z) ∈ HSub.obj (op Z) ↔
            Set.range g.base ⊆ (U : Set V) := by
        intro Z g
        have huZ : yonedaEquiv.symm ((yoneda.map g ≫ u).app (op Z) (𝟙 Z)) = yoneda.map g ≫ u := by
          apply yonedaEquiv.injective; simp [yonedaEquiv]
        have hbaseZ : baseOf (yoneda.map g ≫ u) = g ≫ baseOf u := by
          apply Functor.map_injective yoneda
          rw [hbaseOf, Functor.map_comp, hbaseOf, Category.assoc]
        constructor
        · intro hmem
          rintro _ ⟨z, rfl⟩
          have : Scheme.JointlySurjective Scheme.etalePrecoverage :=
            Scheme.instJointlySurjectivePrecoverage (P := @Etale)
          have hstab : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
            @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
              @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
          obtain ⟨i0, w, hw⟩ := Scheme.Cover.exists_eq (𝒰.pullback₁ (baseOf (yoneda.map g ≫ u))) z
          let i : 𝒰.I₀ := i0
          let pbMap : Limits.pullback (baseOf (yoneda.map g ≫ u)) (𝒰.f i) ⟶
              Limits.pullback (baseOf u) (𝒰.f i) :=
            Limits.pullback.lift
              (Limits.pullback.fst _ _ ≫ g) (Limits.pullback.snd _ _)
              (by rw [Category.assoc, ← hbaseZ, Limits.pullback.condition])
          have hcomp : liftChart (yoneda.map g ≫ u) i = pbMap ≫ liftChart u i := by
            apply Functor.map_injective yoneda
            apply (ha_pb i).hom_ext
            · rw [hliftChart_a, Functor.map_comp, Category.assoc, hliftChart_a,
                ← Category.assoc (yoneda.map pbMap), ← yoneda.map_comp pbMap]
              dsimp only [pbMap]
              rw [Limits.pullback.lift_fst, Functor.map_comp, Category.assoc]
            · rw [← Functor.map_comp, hliftChart_base, Functor.map_comp, Category.assoc,
                ← Functor.map_comp, hliftChart_base, ← Functor.map_comp]
              dsimp only [pbMap]
              rw [Limits.pullback.lift_snd]
          have hmem' := hmem i
          rw [huZ, hcomp] at hmem'
          have hpb_in : pbMap w ∈ Ui i := hmem' ⟨w, rfl⟩
          rw [← hpreU i] at hpb_in
          have hpw : p i (pbMap w) = g z := by
            have h1 : pbMap ≫ p i = Limits.pullback.fst (baseOf (yoneda.map g ≫ u)) (𝒰.f i) ≫ g :=
              Limits.pullback.lift_fst _ _ _
            have h2 := congrArg (fun φ : _ ⟶ V => φ.base w) h1
            change p i (pbMap w) = g ((𝒰.pullback₁ (baseOf (yoneda.map g ≫ u))).f i w) at h2
            exact h2.trans (congrArg g.base hw)
          rwa [← hpw]
        · intro hrange i
          rw [huZ]
          let pbMap : Limits.pullback (baseOf (yoneda.map g ≫ u)) (𝒰.f i) ⟶
              Limits.pullback (baseOf u) (𝒰.f i) :=
            Limits.pullback.lift
              (Limits.pullback.fst _ _ ≫ g) (Limits.pullback.snd _ _)
              (by rw [Category.assoc, ← hbaseZ, Limits.pullback.condition])
          have hcomp : liftChart (yoneda.map g ≫ u) i = pbMap ≫ liftChart u i := by
            apply Functor.map_injective yoneda
            apply (ha_pb i).hom_ext
            · rw [hliftChart_a, Functor.map_comp, Category.assoc, hliftChart_a,
                ← Category.assoc (yoneda.map pbMap), ← yoneda.map_comp pbMap]
              dsimp only [pbMap]
              rw [Limits.pullback.lift_fst, Functor.map_comp, Category.assoc]
            · rw [← Functor.map_comp, hliftChart_base, Functor.map_comp, Category.assoc,
                ← Functor.map_comp, hliftChart_base, ← Functor.map_comp]
              dsimp only [pbMap]
              rw [Limits.pullback.lift_snd]
          rintro _ ⟨w, rfl⟩
          rw [hcomp, Scheme.Hom.comp_apply]
          change pbMap w ∈ Ui i
          rw [← hpreU i, Set.mem_preimage]
          have hpw : p i (pbMap w) =
              g ((Limits.pullback.fst (baseOf (yoneda.map g ≫ u)) (𝒰.f i)) w) := by
            change (pbMap ≫ p i) w = _
            dsimp only [p, pbMap]
            rw [Limits.pullback.lift_fst, Scheme.Hom.comp_apply]
          rw [hpw]
          exact hrange ⟨_, rfl⟩
      have hU_mem : (yoneda.map U.ι ≫ u).app (op (U : Scheme.{u})) (𝟙 _) ∈
          HSub.obj (op (U : Scheme.{u})) :=
        (hfac_iff U.ι).mpr (by rw [U.range_ι])
      let fU : yoneda.obj (U : Scheme.{u}) ⟶ HSub.toFunctor :=
        yonedaEquiv.symm ⟨(yoneda.map U.ι ≫ u).app (op (U : Scheme.{u})) (𝟙 _), hU_mem⟩
      have hfU_w : fU ≫ HSub.ι = yoneda.map U.ι ≫ u := by
        apply yonedaEquiv.injective
        simp [fU, yonedaEquiv]
      refine ⟨U, fU, IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk fU (yoneda.map U.ι) hfU_w) fun s => ?_)⟩
      have hcomp_range : ∀ {Z : Scheme.{u}} (x : s.pt.obj (op Z)),
          Set.range (s.snd.app (op Z) x).base ⊆ (U : Set V) := by
        intro Z x
        let g : Z ⟶ V := s.snd.app (op Z) x
        have hg : (yoneda.map g ≫ u).app (op Z) (𝟙 Z) =
            (HSub.ι.app (op Z)) (s.fst.app (op Z) x) := by
          have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op Z)) x
          have h2 : (yoneda.map g ≫ u).app (op Z) (𝟙 Z) = u.app (op Z) g := by
            simp [yoneda]
          exact h2.trans h1.symm
        rw [← hfac_iff g, hg]
        exact (s.fst.app (op Z) x).2
      let liftS : s.pt ⟶ yoneda.obj (U : Scheme.{u}) :=
        { app := fun Z => TypeCat.ofHom fun x =>
            IsOpenImmersion.lift U.ι (s.snd.app Z x) (by
              rw [U.range_ι]
              exact hcomp_range x)
          naturality := fun {Z₁ Z₂} φ => by
            ext x
            change IsOpenImmersion.lift U.ι (s.snd.app Z₂ (s.pt.map φ x)) _ =
              φ.unop ≫ IsOpenImmersion.lift U.ι (s.snd.app Z₁ x) _
            rw [← cancel_mono U.ι, IsOpenImmersion.lift_fac, Category.assoc,
              IsOpenImmersion.lift_fac]
            exact ConcreteCategory.congr_hom (s.snd.naturality φ) x }
      have hlift_snd : liftS ≫ yoneda.map U.ι = s.snd := by
        ext Z x
        exact IsOpenImmersion.lift_fac U.ι (s.snd.app Z x) _
      have hlift_fst : liftS ≫ fU = s.fst := by
        have : Mono HSub.ι := inferInstance
        rw [← cancel_mono HSub.ι, Category.assoc, hfU_w, ← Category.assoc, hlift_snd]
        exact s.condition.symm
      refine ⟨liftS, hlift_fst, hlift_snd, fun {m} _ hm₂ => ?_⟩
      have : Mono (yoneda.map U.ι) := inferInstance
      rw [← cancel_mono (yoneda.map U.ι), hlift_snd]
      exact hm₂
    refine ⟨fun V u => ?_, fun {V W} u fst snd hpb => ?_⟩
    · obtain ⟨U, fU, hpb⟩ := hrep u
      exact ⟨U, U.ι, fU, hpb⟩
    · obtain ⟨U, fU, hpbU⟩ := hrep u
      let e : W ≅ (U : Scheme.{u}) := yoneda.preimageIso (hpb.isoIsPullback _ _ hpbU)
      have hcomm : e.hom ≫ U.ι = snd := by
        apply Functor.map_injective yoneda
        rw [Functor.map_comp]
        change yoneda.map (yoneda.preimage _) ≫ yoneda.map U.ι = _
        rw [yoneda.map_preimage]
        exact hpb.isoIsPullback_hom_snd _ _ hpbU
      rw [← hcomm]
      exact inferInstance
  have hH_alg : IsAlgebraicSpace HSub.toFunctor :=
    (openPresheaf_algSpace C.space.left.property HSub.ι hOpenH).1
  -- Step 3: For each `i : 𝒰.I₀`, check `b_i : yoneda.obj (P_of i).toBase.smoothLocus ⟶ HSub.toFunctor`
  -- forms a pullback square with `HSub.ι` and `a_of i`.
  have hb_pb : ∀ i : 𝒰.I₀,
      ∃ b : yoneda.obj (↑(P_of i).toBase.smoothLocus : Scheme.{u}) ⟶ HSub.toFunctor,
        IsPullback b (yoneda.map (P_of i).toBase.smoothLocus.ι) HSub.ι (a_of i) := by
    intro i
    have hmem_iff : ∀ {Z : Scheme.{u}} (g : Z ⟶ (P_of i).total),
        (yoneda.map g ≫ a_of i).app (op Z) (𝟙 Z) ∈ HSub.obj (op Z) ↔
          Set.range g.base ⊆ ((P_of i).toBase.smoothLocus : Set (P_of i).total) := by
      intro Z g
      have huZ : yonedaEquiv.symm ((yoneda.map g ≫ a_of i).app (op Z) (𝟙 Z)) =
          yoneda.map g ≫ a_of i := by
        apply yonedaEquiv.injective; simp [yonedaEquiv]
      have hbaseZ : baseOf (yoneda.map g ≫ a_of i) = g ≫ (P_of i).toBase ≫ 𝒰.f i := by
        apply Functor.map_injective yoneda
        simp only [hbaseOf, Category.assoc, (ha_pb i).w, Functor.map_comp]
      constructor
      · intro hmem
        change ∀ k : 𝒰.I₀, Set.range (liftChart (yonedaEquiv.symm _) k).base ⊆ _ at hmem
        rw [huZ] at hmem
        let sec : Z ⟶ Limits.pullback (baseOf (yoneda.map g ≫ a_of i)) (𝒰.f i) :=
          Limits.pullback.lift (𝟙 Z) (g ≫ (P_of i).toBase)
            (by rw [Category.id_comp, hbaseZ, Category.assoc])
        have hsec : sec ≫ liftChart (yoneda.map g ≫ a_of i) i = g := by
          apply Functor.map_injective yoneda
          apply (ha_pb i).hom_ext
          · rw [Functor.map_comp, Category.assoc, hliftChart_a, ← Category.assoc,
              ← Functor.map_comp]
            have hfst : sec ≫ Limits.pullback.fst (baseOf (yoneda.map g ≫ a_of i)) (𝒰.f i) = 𝟙 Z :=
              Limits.pullback.lift_fst _ _ _
            rw [hfst, yoneda.map_id, Category.id_comp]
          · rw [Functor.map_comp, Category.assoc, ← Functor.map_comp, hliftChart_base,
              ← Functor.map_comp]
            exact congrArg yoneda.map (Limits.pullback.lift_snd _ _ _)
        rintro _ ⟨z, rfl⟩
        rw [← hsec, Scheme.Hom.comp_apply]
        exact hmem i ⟨sec z, rfl⟩
      · intro hrange k
        rw [huZ]
        rintro _ ⟨w, rfl⟩
        let f1 := Limits.pullback.fst (baseOf (yoneda.map g ≫ a_of i)) (𝒰.f k) ≫ g
        let f2 := liftChart (yoneda.map g ≫ a_of i) k
        have hEq : yoneda.map f1 ≫ a_of i = yoneda.map f2 ≫ a_of k := by
          rw [hliftChart_a]
          simp [f1]
        have hOV := hoverlap i k f1 f2 hEq
        have hw1 : w ∈ (f1 : _ → _) ⁻¹' ((P_of i).toBase.smoothLocus : Set (P_of i).total) := by
          simpa [f1, Scheme.Hom.comp_apply] using hrange ⟨_, rfl⟩
        rw [hOV] at hw1
        exact hw1
    have hS_mem : (yoneda.map (P_of i).toBase.smoothLocus.ι ≫ a_of i).app
        (op (↑(P_of i).toBase.smoothLocus : Scheme.{u})) (𝟙 _) ∈
        HSub.obj (op (↑(P_of i).toBase.smoothLocus : Scheme.{u})) :=
      (hmem_iff _).mpr (by rw [(P_of i).toBase.smoothLocus.range_ι])
    let b : yoneda.obj (↑(P_of i).toBase.smoothLocus : Scheme.{u}) ⟶ HSub.toFunctor :=
      yonedaEquiv.symm ⟨_, hS_mem⟩
    have hb_w : b ≫ HSub.ι = yoneda.map (P_of i).toBase.smoothLocus.ι ≫ a_of i := by
      apply yonedaEquiv.injective; simp [b, yonedaEquiv]
    refine ⟨b, IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk b (yoneda.map (P_of i).toBase.smoothLocus.ι) hb_w)
        fun s => ?_)⟩
    have hrange : ∀ {Z : Scheme.{u}} (x : s.pt.obj (op Z)),
        Set.range (s.snd.app (op Z) x).base ⊆
          ((P_of i).toBase.smoothLocus : Set (P_of i).total) := by
      intro Z x
      let g : Z ⟶ (P_of i).total := s.snd.app (op Z) x
      have hg : (yoneda.map g ≫ a_of i).app (op Z) (𝟙 Z) =
          (HSub.ι.app (op Z)) (s.fst.app (op Z) x) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op Z)) x
        have h2 : (yoneda.map g ≫ a_of i).app (op Z) (𝟙 Z) = (a_of i).app (op Z) g := by
          simp [yoneda]
        exact h2.trans h1.symm
      rw [← hmem_iff g, hg]
      exact (s.fst.app (op Z) x).2
    let liftS : s.pt ⟶ yoneda.obj (↑(P_of i).toBase.smoothLocus : Scheme.{u}) :=
      { app := fun Z => TypeCat.ofHom fun x =>
          IsOpenImmersion.lift (P_of i).toBase.smoothLocus.ι (s.snd.app Z x) (by
            rw [(P_of i).toBase.smoothLocus.range_ι]
            exact hrange x)
        naturality := fun {Z₁ Z₂} φ => by
          ext x
          change IsOpenImmersion.lift (P_of i).toBase.smoothLocus.ι (s.snd.app Z₂ (s.pt.map φ x)) _ =
            φ.unop ≫ IsOpenImmersion.lift (P_of i).toBase.smoothLocus.ι (s.snd.app Z₁ x) _
          rw [← cancel_mono (P_of i).toBase.smoothLocus.ι, IsOpenImmersion.lift_fac,
            Category.assoc, IsOpenImmersion.lift_fac]
          exact ConcreteCategory.congr_hom (s.snd.naturality φ) x }
    have hlift_snd : liftS ≫ yoneda.map (P_of i).toBase.smoothLocus.ι = s.snd := by
      ext Z x
      exact IsOpenImmersion.lift_fac (P_of i).toBase.smoothLocus.ι (s.snd.app Z x) _
    have hlift_fst : liftS ≫ b = s.fst := by
      have : Mono HSub.ι := inferInstance
      rw [← cancel_mono HSub.ι, Category.assoc, hb_w, ← Category.assoc, hlift_snd]
      exact s.condition.symm
    refine ⟨liftS, hlift_fst, hlift_snd, fun {m} _ hm₂ => ?_⟩
    have : Mono (yoneda.map (P_of i).toBase.smoothLocus.ι) := inferInstance
    rw [← cancel_mono (yoneda.map (P_of i).toBase.smoothLocus.ι), hlift_snd]
    exact hm₂
  -- Step 4: For every `m : ℕ`, prove `power.left` is an algebraic space with an étale presentation
  -- smooth of relative dimension `m` over `T`.
  let smoothCurve : Over (yoneda.obj T) := Over.mk (HSub.ι ≫ pT)
  have hPower : ∀ (m : ℕ),
      let factors := fun _ : Fin m => smoothCurve
      let power := ∏ᶜ factors
      IsAlgebraicSpace power.left ∧
      (∃ (E U : Scheme.{u}) (q : E ⟶ U) (u : U ⟶ T) (a : yoneda.obj E ⟶ power.left),
        LocallyOfFiniteType q ∧ Etale u ∧ Surjective u ∧ EtaleAtlas a ∧
        IsPullback a (yoneda.map q) power.hom (yoneda.map u)) ∧
      ∃ π : EtalePresentation power.left,
        SmoothOfRelativeDimension m (yoneda.preimage (π.a ≫ power.hom)) ∧
        LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ power.hom)) := by
    intro m
    dsimp only
    let factors := fun _ : Fin m => smoothCurve
    let power := ∏ᶜ factors
    -- Step 4a: `IsAlgebraicSpace power.left` by induction on `m`.
    have hPowerAlg : ∀ k : ℕ, IsAlgebraicSpace (∏ᶜ (fun _ : Fin k => smoothCurve)).left := by
      intro k
      induction k with
      | zero =>
        let e0 : (∏ᶜ (fun _ : Fin 0 => smoothCurve)).left ≅ yoneda.obj T :=
          { hom := (∏ᶜ (fun _ : Fin 0 => smoothCurve)).hom
            inv := (Pi.lift (f := fun _ : Fin 0 => smoothCurve)
              (P := Over.mk (𝟙 (yoneda.obj T))) fun i => Fin.elim0 i).left
            hom_inv_id := by
              have hhom : Over.homMk ((∏ᶜ (fun _ : Fin 0 => smoothCurve)).hom) rfl ≫
                  Pi.lift (f := fun _ : Fin 0 => smoothCurve)
                    (P := Over.mk (𝟙 (yoneda.obj T))) (fun i => Fin.elim0 i) =
                  𝟙 (∏ᶜ (fun _ : Fin 0 => smoothCurve)) := by
                apply Pi.hom_ext; intro i; exact Fin.elim0 i
              exact congrArg CommaMorphism.left hhom
            inv_hom_id := Over.w (Pi.lift (f := fun _ : Fin 0 => smoothCurve)
              (P := Over.mk (𝟙 (yoneda.obj T))) fun i => Fin.elim0 i) }
        exact IsAlgebraicSpace.of_iso e0.symm (IsAlgebraicSpace.yoneda_obj T)
      | succ k ih =>
        let Pk := ∏ᶜ (fun _ : Fin k => smoothCurve)
        let Psucc := ∏ᶜ (fun _ : Fin (k + 1) => smoothCurve)
        let pb := Limits.pullback Pk.hom smoothCurve.hom
        let pbOver : Over (yoneda.obj T) :=
          Over.mk (Limits.pullback.fst Pk.hom smoothCurve.hom ≫ Pk.hom)
        let toPk : Psucc ⟶ Pk :=
          Pi.lift (f := fun _ : Fin k => smoothCurve) (P := Psucc)
            (fun i => Pi.π (fun _ : Fin (k + 1) => smoothCurve) i.castSucc)
        let fromPb : pbOver ⟶ Psucc :=
          Pi.lift (f := fun _ : Fin (k + 1) => smoothCurve) (P := pbOver)
            (Fin.lastCases
              (Over.homMk (Limits.pullback.snd Pk.hom smoothCurve.hom)
                Limits.pullback.condition.symm)
              (fun i => Over.homMk
                (Limits.pullback.fst Pk.hom smoothCurve.hom ≫
                  (Pi.π (fun _ : Fin k => smoothCurve) i).left)
                (by
                  change (Limits.pullback.fst Pk.hom smoothCurve.hom ≫
                    (Pi.π (fun _ : Fin k => smoothCurve) i).left) ≫ smoothCurve.hom =
                    Limits.pullback.fst Pk.hom smoothCurve.hom ≫ Pk.hom
                  rw [Category.assoc, Over.w])))
        let toPb : Psucc ⟶ pbOver :=
          Over.homMk
            (Limits.pullback.lift toPk.left
              (Pi.π (fun _ : Fin (k + 1) => smoothCurve) (Fin.last k)).left
              (by rw [Over.w, Over.w]))
            (by
              change Limits.pullback.lift _ _ _ ≫ Limits.pullback.fst Pk.hom smoothCurve.hom ≫ Pk.hom =
                Psucc.hom
              rw [← Category.assoc, Limits.pullback.lift_fst, Over.w])
        let eS : Psucc.left ≅ pb :=
          { hom := toPb.left
            inv := fromPb.left
            hom_inv_id := by
              have hhom : toPb ≫ fromPb = 𝟙 Psucc := by
                apply Pi.hom_ext
                refine Fin.lastCases ?_ fun i => ?_
                · ext1
                  change toPb.left ≫ (fromPb ≫ Pi.π _ (Fin.last k)).left = _
                  dsimp only [fromPb]
                  rw [Pi.lift_comp_π]
                  simp [toPb, Fin.lastCases_last]
                · ext1
                  change toPb.left ≫ (fromPb ≫ Pi.π _ i.castSucc).left = _
                  dsimp only [fromPb]
                  rw [Pi.lift_comp_π]
                  simp only [Fin.lastCases_castSucc, Over.homMk_left, ← Category.assoc,
                    toPb, Limits.pullback.lift_fst]
                  change (toPk ≫ Pi.π (fun _ : Fin k => smoothCurve) i).left = _
                  dsimp only [toPk]
                  rw [Pi.lift_comp_π]
                  rfl
              exact congrArg CommaMorphism.left hhom
            inv_hom_id := by
              apply Limits.pullback.hom_ext
              · simp only [toPb, Over.homMk_left, Category.assoc, Limits.pullback.lift_fst,
                  Category.id_comp]
                have hhom : fromPb ≫ toPk =
                    Over.homMk (U := pbOver) (V := Pk)
                      (Limits.pullback.fst Pk.hom smoothCurve.hom) rfl := by
                  apply Pi.hom_ext
                  intro i
                  dsimp only [toPk]
                  rw [Category.assoc, Pi.lift_comp_π]
                  dsimp only [fromPb]
                  rw [Pi.lift_comp_π]
                  ext1
                  simp [Fin.lastCases_castSucc]
                exact congrArg CommaMorphism.left hhom
              · simp only [toPb, Over.homMk_left, Category.assoc, Limits.pullback.lift_snd,
                  Category.id_comp]
                change (fromPb ≫ Pi.π (fun _ : Fin (k + 1) => smoothCurve) (Fin.last k)).left = _
                dsimp only [fromPb]
                rw [Pi.lift_comp_π]
                simp [Fin.lastCases_last] }
        exact IsAlgebraicSpace.of_iso eS.symm
          (isAlgebraicSpace_pullback Pk.hom smoothCurve.hom ih hH_alg (IsAlgebraicSpace.yoneda_obj T))
    -- Step 4b: Over each `𝒰.X i`, `H_i := (P_of i).toBase.smoothLocus` is smooth of rel dim 1.
    let Hi (i : 𝒰.I₀) : Scheme.{u} := ↑(P_of i).toBase.smoothLocus
    let πi (i : 𝒰.I₀) : Hi i ⟶ 𝒰.X i := (P_of i).toBase.smoothLocus.ι ≫ (P_of i).toBase
    have hπi_sm (i : 𝒰.I₀) : SmoothOfRelativeDimension 1 (πi i) :=
      Scheme.Hom.smoothOfRelativeDimension_smoothLocus_ι_comp (P_of i).toBase
    -- The `m`-fold fibre power `Ei i` of `Hi i` over `𝒰.X i`.
    let Ei (i : 𝒰.I₀) : Scheme.{u} := widePullback (𝒰.X i) (fun _ : Fin m => Hi i) (fun _ : Fin m => πi i)
    let qi (i : 𝒰.I₀) : Ei i ⟶ 𝒰.X i := WidePullback.base (fun _ : Fin m => πi i)
    have hqi_sm : ∀ (i : 𝒰.I₀) (k : ℕ),
        SmoothOfRelativeDimension k (WidePullback.base (fun _ : Fin k => πi i)) := by
      intro i k
      induction k with
      | zero =>
        let e0 : widePullback (𝒰.X i) (fun _ : Fin 0 => Hi i) (fun _ : Fin 0 => πi i) ≅ 𝒰.X i :=
          { hom := WidePullback.base (fun _ : Fin 0 => πi i)
            inv := WidePullback.lift (𝟙 (𝒰.X i)) (fun r => Fin.elim0 r) (fun r => Fin.elim0 r)
            hom_inv_id := by
              apply WidePullback.hom_ext
              · intro r; exact Fin.elim0 r
              · simp
            inv_hom_id := by simp }
        have : IsIso (WidePullback.base (fun _ : Fin 0 => πi i)) := e0.isIso_hom
        exact inferInstance
      | succ k ih =>
        let Wk := widePullback (𝒰.X i) (fun _ : Fin k => Hi i) (fun _ : Fin k => πi i)
        let Wsucc := widePullback (𝒰.X i) (fun _ : Fin (k + 1) => Hi i) (fun _ : Fin (k + 1) => πi i)
        let pb := Limits.pullback (WidePullback.base (fun _ : Fin k => πi i)) (πi i)
        let eS : Wsucc ≅ pb :=
          { hom := Limits.pullback.lift
              (WidePullback.lift (WidePullback.base _)
                (fun r => WidePullback.π _ r.castSucc)
                (fun r => WidePullback.π_arrow _ r.castSucc))
              (WidePullback.π _ (Fin.last k))
              (by simp [WidePullback.π_arrow])
            inv := WidePullback.lift
              (Limits.pullback.fst _ _ ≫ WidePullback.base _)
              (Fin.lastCases (Limits.pullback.snd _ _)
                (fun r => Limits.pullback.fst _ _ ≫ WidePullback.π _ r))
              (Fin.lastCases (by simp [Fin.lastCases_last, Limits.pullback.condition])
                (fun r => by simp [Fin.lastCases_castSucc, Category.assoc, WidePullback.π_arrow]))
            hom_inv_id := by
              apply WidePullback.hom_ext
              · refine Fin.lastCases ?_ fun r => ?_
                · simp [Fin.lastCases_last]
                · simp [Fin.lastCases_castSucc]
              · simp
            inv_hom_id := by
              apply Limits.pullback.hom_ext
              · apply WidePullback.hom_ext
                · intro r; simp [Fin.lastCases_castSucc]
                · simp
              · simp [Fin.lastCases_last] }
        have hcomp : WidePullback.base (fun _ : Fin (k + 1) => πi i) =
            eS.hom ≫ Limits.pullback.fst _ _ ≫ WidePullback.base (fun _ : Fin k => πi i) := by
          simp [eS]
        have h1 : SmoothOfRelativeDimension 1
            (Limits.pullback.fst (WidePullback.base (fun _ : Fin k => πi i)) (πi i)) :=
          (inferInstance : MorphismProperty.IsStableUnderBaseChange
            (@SmoothOfRelativeDimension 1)).of_isPullback
            (IsPullback.of_hasPullback (WidePullback.base (fun _ : Fin k => πi i)) (πi i)).flip
            (hπi_sm i)
        have h2 : SmoothOfRelativeDimension (1 + k)
            (Limits.pullback.fst (WidePullback.base (fun _ : Fin k => πi i)) (πi i) ≫
              WidePullback.base (fun _ : Fin k => πi i)) := by
          have := h1
          have := ih
          exact inferInstance
        rw [Nat.add_comm 1 k] at h2
        rw [hcomp]
        have := h2
        have : IsIso eS.hom := eS.isIso_hom
        have : Etale eS.hom := inferInstance
        exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp (k + 1) eS.hom _
    -- Each `yoneda.obj (Ei i)` is the pullback of `power.hom` along `yoneda.map (𝒰.f i)`.
    have hEi_pb : ∀ i : 𝒰.I₀,
        ∃ (ai : yoneda.obj (Ei i) ⟶ power.left),
          IsPullback ai (yoneda.map (qi i)) power.hom (yoneda.map (𝒰.f i)) := by
      intro i
      obtain ⟨bi, hbi⟩ := hb_pb i
      have hbi_base : IsPullback bi (yoneda.map (πi i)) smoothCurve.hom (yoneda.map (𝒰.f i)) := by
        dsimp only [πi, smoothCurve]
        rw [Functor.map_comp]
        exact hbi.paste_vert (ha_pb i)
      let aiOver : Over.mk (X := yoneda.obj T) (yoneda.map (qi i ≫ 𝒰.f i)) ⟶ power :=
        Pi.lift (f := factors) fun r =>
          Over.homMk (U := Over.mk (X := yoneda.obj T) (yoneda.map (qi i ≫ 𝒰.f i)))
            (V := factors r)
            (yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi)
            (by
              change (yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi) ≫
                smoothCurve.hom = yoneda.map (qi i ≫ 𝒰.f i)
              rw [Category.assoc, hbi_base.w, ← Category.assoc, ← Functor.map_comp,
                WidePullback.π_arrow, Functor.map_comp])
      refine ⟨aiOver.left, IsPullback.of_isLimit
        (PullbackCone.isLimitAux'
          (PullbackCone.mk aiOver.left (yoneda.map (qi i))
            (by rw [← Functor.map_comp]; exact Over.w aiOver))
          fun s => ?_)⟩
      -- Map `s.pt ⟶ yoneda.obj (Ei i)` via universal property of `WidePullback`.
      let hlift_r : ∀ (r : Fin m) {Z : Scheme.{u}} (x : s.pt.obj (op Z)),
          Z ⟶ Hi i := fun r Z x =>
        yoneda.preimage (hbi_base.lift
          (yonedaEquiv.symm (s.fst.app (op Z) x) ≫ (Pi.π factors r).left)
          (yoneda.map (s.snd.app (op Z) x))
          (by
            rw [Category.assoc, Over.w]
            have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op Z)) x
            apply yonedaEquiv.injective
            simpa [yonedaEquiv] using h1))
      have hlift_r_base : ∀ (r : Fin m) {Z : Scheme.{u}} (x : s.pt.obj (op Z)),
          hlift_r r x ≫ πi i = s.snd.app (op Z) x := fun r Z x => by
        apply Functor.map_injective yoneda
        rw [Functor.map_comp]
        dsimp only [hlift_r]
        rw [yoneda.map_preimage, hbi_base.lift_snd]
      let liftS : s.pt ⟶ yoneda.obj (Ei i) :=
        { app := fun Z => TypeCat.ofHom fun x =>
            WidePullback.lift (s.snd.app Z x) (fun r => hlift_r r x)
              (fun r => hlift_r_base r x)
          naturality := fun {Z₁ Z₂} φ => by
            ext x
            change WidePullback.lift (s.snd.app Z₂ (s.pt.map φ x))
                (fun r => hlift_r r (s.pt.map φ x)) (fun r => hlift_r_base r (s.pt.map φ x)) =
              φ.unop ≫ WidePullback.lift (s.snd.app Z₁ x) (fun r => hlift_r r x)
                (fun r => hlift_r_base r x)
            apply WidePullback.hom_ext
            · intro r
              rw [WidePullback.lift_π, Category.assoc, WidePullback.lift_π]
              apply Functor.map_injective yoneda
              apply hbi_base.hom_ext
              · rw [Functor.map_comp, Category.assoc]
                dsimp only [hlift_r]
                rw [yoneda.map_preimage, yoneda.map_preimage, hbi_base.lift_fst,
                  hbi_base.lift_fst, ← Category.assoc]
                congr 1
                apply yonedaEquiv.injective
                rw [yonedaEquiv_map_comp]
                simp [yonedaEquiv]
              · simp only [Functor.map_comp, Category.assoc]
                dsimp only [hlift_r]
                rw [yoneda.map_preimage, yoneda.map_preimage, hbi_base.lift_snd,
                  hbi_base.lift_snd, ← Functor.map_comp]
                exact congrArg yoneda.map (ConcreteCategory.congr_hom (s.snd.naturality φ) x)
            · rw [WidePullback.lift_base, Category.assoc, WidePullback.lift_base]
              exact ConcreteCategory.congr_hom (s.snd.naturality φ) x }
      have hlift_snd : liftS ≫ yoneda.map (qi i) = s.snd := by
        ext Z x
        change WidePullback.lift (s.snd.app Z x) _ _ ≫ WidePullback.base _ = s.snd.app Z x
        rw [WidePullback.lift_base]
      have hlift_fst : liftS ≫ aiOver.left = s.fst := by
        have hhom : (Over.homMk (U := Over.mk (s.fst ≫ power.hom)) (V := power) (liftS ≫ aiOver.left)
            (by
              change (liftS ≫ aiOver.left) ≫ power.hom = s.fst ≫ power.hom
              rw [Category.assoc]
              have hw : aiOver.left ≫ power.hom = yoneda.map (qi i ≫ 𝒰.f i) := Over.w aiOver
              rw [hw, Functor.map_comp, ← Category.assoc, hlift_snd]
              exact s.condition.symm) : Over.mk (s.fst ≫ power.hom) ⟶ power) =
            Over.homMk s.fst rfl := by
          apply Pi.hom_ext
          intro r
          ext Z x
          have hπ : aiOver.left ≫ (Pi.π factors r).left =
              yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi := by
            have h := congrArg CommaMorphism.left (Pi.lift_comp_π
              (fun r => Over.homMk
                (U := Over.mk (X := yoneda.obj T) (yoneda.map (qi i ≫ 𝒰.f i)))
                (V := factors r)
                (yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi)
                (by
                  change (yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi) ≫
                    smoothCurve.hom = yoneda.map (qi i ≫ 𝒰.f i)
                  rw [Category.assoc, hbi_base.w, ← Category.assoc, ← Functor.map_comp,
                    WidePullback.π_arrow, Functor.map_comp])) r)
            exact h
          have h1 : (liftS ≫ aiOver.left ≫ (Pi.π factors r).left).app Z x =
              ((yoneda.map (hlift_r r x)) ≫ bi).app Z (𝟙 Z.unop) := by
            rw [hπ]
            change bi.app Z ((liftS.app Z x) ≫ WidePullback.π (fun _ : Fin m => πi i) r) = _
            change bi.app Z (WidePullback.lift (s.snd.app Z x) (fun r => hlift_r r x) _ ≫
              WidePullback.π (fun _ : Fin m => πi i) r) = _
            rw [WidePullback.lift_π]
            simp [yoneda]
          have h2 : (yoneda.map (hlift_r r x) ≫ bi) =
              yonedaEquiv.symm (s.fst.app Z x) ≫ (Pi.π factors r).left := by
            dsimp only [hlift_r]
            rw [yoneda.map_preimage, hbi_base.lift_fst]
          simpa [Category.assoc, h2, yonedaEquiv] using h1
        exact congrArg CommaMorphism.left hhom
      refine ⟨liftS, hlift_fst, hlift_snd, fun {m'} hm₁ hm₂ => ?_⟩
      ext ⟨Z⟩ x
      apply WidePullback.hom_ext
      · intro r
        change (m'.app (op Z) x) ≫ WidePullback.π (fun _ : Fin m => πi i) r =
          WidePullback.lift (s.snd.app (op Z) x) (fun r => hlift_r r x) _ ≫
            WidePullback.π (fun _ : Fin m => πi i) r
        rw [WidePullback.lift_π]
        apply Functor.map_injective yoneda
        apply hbi_base.hom_ext
        · rw [Functor.map_comp, Category.assoc]
          dsimp only [hlift_r]
          rw [yoneda.map_preimage, hbi_base.lift_fst]
          have hπ : aiOver.left ≫ (Pi.π factors r).left =
              yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi :=
            congrArg CommaMorphism.left (Pi.lift_comp_π
              (fun r => Over.homMk
                (U := Over.mk (X := yoneda.obj T) (yoneda.map (qi i ≫ 𝒰.f i)))
                (V := factors r)
                (yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi)
                (by
                  change (yoneda.map (WidePullback.π (fun _ : Fin m => πi i) r) ≫ bi) ≫
                    smoothCurve.hom = yoneda.map (qi i ≫ 𝒰.f i)
                  rw [Category.assoc, hbi_base.w, ← Category.assoc, ← Functor.map_comp,
                    WidePullback.π_arrow, Functor.map_comp])) r)
          have h1 := ConcreteCategory.congr_hom
            (NatTrans.congr_app (congrArg (· ≫ (Pi.π factors r).left) hm₁) (op Z)) x
          apply yonedaEquiv.injective
          simpa [yonedaEquiv, Category.assoc, hπ] using h1
        · rw [Functor.map_comp, Category.assoc]
          dsimp only [hlift_r]
          rw [yoneda.map_preimage, hbi_base.lift_snd,
            ← Functor.map_comp (f := WidePullback.π (fun _ : Fin m => πi i) r),
            WidePullback.π_arrow, ← Functor.map_comp]
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ (op Z)) x
          exact congrArg yoneda.map h2
      · change (m'.app (op Z) x) ≫ qi i =
          WidePullback.lift (s.snd.app (op Z) x) _ _ ≫ WidePullback.base _
        rw [WidePullback.lift_base]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ (op Z)) x
    -- Glue the `ai : yoneda.obj (Ei i) ⟶ power.left` into an étale atlas `aTot : yoneda.obj (∐ Ei) ⟶ power.left`.
    let E_tot : Scheme.{u} := ∐ Ei
    let U_tot : Scheme.{u} := ∐ 𝒰.X
    let q_tot : E_tot ⟶ U_tot := Limits.Sigma.map qi
    let u_tot : U_tot ⟶ T := Limits.Sigma.desc 𝒰.f
    have hu_et : Etale u_tot := by
      have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
      rw [IsZariskiLocalAtSource.iff_of_openCover (P := @Etale) (sigmaOpenCover 𝒰.X)]
      intro i
      change Etale (Sigma.ι 𝒰.X i ≫ Limits.Sigma.desc 𝒰.f)
      rw [colimit.ι_desc]
      exact 𝒰.map_prop i
    have hu_surj : Surjective u_tot := by
      refine ⟨fun t => ?_⟩
      have : Scheme.JointlySurjective Scheme.etalePrecoverage :=
        Scheme.instJointlySurjectivePrecoverage (P := @Etale)
      obtain ⟨i, x, hx⟩ := Scheme.Cover.exists_eq 𝒰 t
      refine ⟨(Sigma.ι 𝒰.X i) x, ?_⟩
      rw [← Scheme.Hom.comp_apply, colimit.ι_desc]
      exact hx
    have hq_sm : SmoothOfRelativeDimension m (q_tot ≫ u_tot) := by
      rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension m)
        (sigmaOpenCover Ei)]
      intro i0
      let i : 𝒰.I₀ := i0
      change SmoothOfRelativeDimension m (Sigma.ι Ei i ≫ q_tot ≫ u_tot)
      have hcomp : Sigma.ι Ei i ≫ q_tot ≫ u_tot = qi i ≫ 𝒰.f i := by
        dsimp only [q_tot, u_tot, E_tot, U_tot]
        rw [← Category.assoc, Limits.Sigma.ι_map, Category.assoc, Limits.Sigma.ι_comp_desc]
      rw [hcomp]
      have : SmoothOfRelativeDimension m (qi i) := hqi_sm i m
      have : Etale (𝒰.f i) := 𝒰.map_prop i
      have : SmoothOfRelativeDimension 0 (𝒰.f i) := inferInstance
      have hsm : SmoothOfRelativeDimension (m + 0) (qi i ≫ 𝒰.f i) := inferInstance
      simpa using hsm
    have hq_lfp : LocallyOfFinitePresentation (q_tot ≫ u_tot) := by
      have : SmoothOfRelativeDimension m (q_tot ≫ u_tot) := hq_sm
      have : Smooth (q_tot ≫ u_tot) := SmoothOfRelativeDimension.smooth m (q_tot ≫ u_tot)
      exact inferInstance
    -- Use Zariski descent of `power.left` (an fppf sheaf!) to glue `ai : yoneda.obj (Ei i) ⟶ power.left`
    -- along the disjoint open cover `sigmaOpenCover Ei` of `E_tot`.
    let ai_of (i : 𝒰.I₀) : yoneda.obj (Ei i) ⟶ power.left := (hEi_pb i).choose
    have hai_pb (i : 𝒰.I₀) :
        IsPullback (ai_of i) (yoneda.map (qi i)) power.hom (yoneda.map (𝒰.f i)) :=
      (hEi_pb i).choose_spec
    have hPowerSheaf : Presheaf.IsSheaf Scheme.zariskiTopology power.left := by
      rw [isSheaf_iff_isSheaf_of_type]
      exact Presieve.isSheaf_of_le power.left AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology
        ((isSheaf_iff_isSheaf_of_type _ _).1 (hPowerAlg m).isSheaf)
    have hSubEmpty : ∀ (Z : Scheme.{u}), IsEmpty Z → Subsingleton (power.left.obj (op Z)) := by
      intro Z hZ
      refine ⟨fun x y => ?_⟩
      let emptyCov : Z.OpenCover :=
        { I₀ := PEmpty.{u + 1}
          X := fun i => PEmpty.elim i
          f := fun i => PEmpty.elim i
          mem₀ := by
            rw [Scheme.presieve₀_mem_precoverage_iff]
            exact ⟨fun z => (hZ.false z).elim, fun i => i.elim⟩ }
      have hbot : (⊥ : Sieve Z) ∈ Scheme.zariskiTopology Z := by
        have hmem := Scheme.Cover.mem_grothendieckTopology emptyCov
        have heq : Sieve.ofArrows emptyCov.X emptyCov.f = ⊥ := by
          ext W g
          simp only [Sieve.bot_apply, iff_false]
          rintro ⟨_, _, _, ⟨i⟩, _⟩
          exact i.elim
        rwa [heq] at hmem
      exact ((isSheaf_iff_isSheaf_of_type Scheme.zariskiTopology power.left).1 hPowerSheaf
        ⊥ hbot).isSeparatedFor.ext fun _ _ hf => hf.elim
    let covE := sigmaOpenCover Ei
    have hcovE_unpack : ∀ {Z : Scheme.{u}} {g : Z ⟶ E_tot},
        Sieve.ofArrows covE.X covE.f g → ∃ (i : 𝒰.I₀) (h : Z ⟶ Ei i), h ≫ Sigma.ι Ei i = g := by
      rintro Z g ⟨_, h, _, ⟨i⟩, hh⟩
      exact ⟨i, h, hh⟩
    let sfE : Presieve.FamilyOfElements power.left (Sieve.ofArrows covE.X covE.f).arrows :=
      fun Z g hg => by
        let i : 𝒰.I₀ := (hcovE_unpack hg).choose
        let h : Z ⟶ Ei i := (hcovE_unpack hg).choose_spec.choose
        exact (ai_of i).app (op Z) h
    have hsfE_compat : sfE.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ hcomm
      have hcompat_gen : ∀ (i₁ i₂ : 𝒰.I₀) (p₁ : Y₁ ⟶ Ei i₁) (p₂ : Y₂ ⟶ Ei i₂),
          p₁ ≫ Sigma.ι Ei i₁ = f₁ → p₂ ≫ Sigma.ι Ei i₂ = f₂ →
          power.left.map g₁.op ((ai_of i₁).app (op Y₁) p₁) =
            power.left.map g₂.op ((ai_of i₂).app (op Y₂) p₂) := by
        intro i₁ i₂ p₁ p₂ hp₁ hp₂
        have heq_tot : (g₁ ≫ p₁) ≫ Sigma.ι Ei i₁ = (g₂ ≫ p₂) ≫ Sigma.ι Ei i₂ := by
          rw [Category.assoc, hp₁, Category.assoc, hp₂, hcomm]
        by_cases hi : i₁ = i₂
        · subst hi
          have : Mono (Sigma.ι Ei i₁) := inferInstance
          have hp12 : g₁ ≫ p₁ = g₂ ≫ p₂ := (cancel_mono (Sigma.ι Ei i₁)).mp heq_tot
          have h1 := ConcreteCategory.congr_hom ((ai_of i₁).naturality g₁.op) p₁
          have h2 := ConcreteCategory.congr_hom ((ai_of i₁).naturality g₂.op) p₂
          change ((ai_of i₁).app (op Y₁) ≫ power.left.map g₁.op) p₁ =
            ((ai_of i₁).app (op Y₂) ≫ power.left.map g₂.op) p₂
          rw [← h1, ← h2]
          exact congrArg ((ai_of i₁).app (op Z)) hp12
        · have hZempty : IsEmpty Z := by
            refine ⟨fun z => ?_⟩
            have hpt := congrArg (fun φ : Z ⟶ E_tot => φ.base z) heq_tot
            have hdisj := isEmpty_pullback_sigmaι_of_ne (g := Ei) hi
            obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
              ((g₁ ≫ p₁) z) ((g₂ ≫ p₂) z) (by simpa [Scheme.Hom.comp_apply] using hpt)
            exact hdisj.false w
          exact (hSubEmpty Z hZempty).elim _ _
      exact hcompat_gen _ _ _ _ (hcovE_unpack h₁).choose_spec.choose_spec
        (hcovE_unpack h₂).choose_spec.choose_spec
    have hcovE_mem : Sieve.ofArrows covE.X covE.f ∈ Scheme.zariskiTopology E_tot :=
      Scheme.Cover.mem_grothendieckTopology covE
    obtain ⟨xTot, hxTot, hxTot_uniq⟩ :=
      ((isSheaf_iff_isSheaf_of_type Scheme.zariskiTopology power.left).1 hPowerSheaf)
        (Sieve.ofArrows covE.X covE.f) hcovE_mem sfE hsfE_compat
    let aTot : yoneda.obj E_tot ⟶ power.left := yonedaEquiv.symm xTot
    have haTot_ι (i : 𝒰.I₀) : yoneda.map (Sigma.ι Ei i) ≫ aTot = ai_of i := by
      apply yonedaEquiv.injective
      have hmem_i : Sieve.ofArrows covE.X covE.f (Sigma.ι Ei i) :=
        ⟨Ei i, 𝟙 (Ei i), Sigma.ι Ei i, ⟨i⟩, Category.id_comp _⟩
      have h1 : power.left.map (Sigma.ι Ei i).op xTot = sfE (Sigma.ι Ei i) hmem_i :=
        hxTot (Sigma.ι Ei i) hmem_i
      have hsf_val_gen : ∀ (j : 𝒰.I₀) (h : Ei i ⟶ Ei j), h ≫ Sigma.ι Ei j = Sigma.ι Ei i →
          (ai_of j).app (op (Ei i)) h = (ai_of i).app (op (Ei i)) (𝟙 (Ei i)) := by
        intro j h hh
        by_cases hij : j = i
        · subst hij
          have : Mono (Sigma.ι Ei j) := inferInstance
          have hh1 : h = 𝟙 (Ei j) :=
            (cancel_mono (Sigma.ι Ei j)).mp (hh.trans (Category.id_comp _).symm)
          rw [hh1]
        · have hEmpty : IsEmpty (Ei i) := by
            refine ⟨fun z => ?_⟩
            have hpt := congrArg (fun φ : Ei i ⟶ E_tot => φ.base z) hh
            obtain ⟨w, -, -⟩ := Scheme.Pullback.exists_preimage_pullback
              (h z) z (by simpa [Scheme.Hom.comp_apply] using hpt)
            exact (isEmpty_pullback_sigmaι_of_ne (g := Ei) hij).false w
          exact (hSubEmpty (Ei i) hEmpty).elim _ _
      have hsf_val : sfE (Sigma.ι Ei i) hmem_i = (ai_of i).app (op (Ei i)) (𝟙 (Ei i)) :=
        hsf_val_gen _ _ (hcovE_unpack hmem_i).choose_spec.choose_spec
      rw [yonedaEquiv_map_comp]
      change power.left.map (Sigma.ι Ei i).op (yonedaEquiv (yonedaEquiv.symm xTot)) =
        (ai_of i).app (op (Ei i)) (𝟙 (Ei i))
      rw [Equiv.apply_symm_apply]
      exact h1.trans hsf_val
    have haTot_w : aTot ≫ power.hom = yoneda.map q_tot ≫ yoneda.map u_tot := by
      rw [← Functor.map_comp]
      apply yonedaEquiv.injective
      have hSheafT : Presheaf.IsSheaf Scheme.zariskiTopology (yoneda.obj T) := by
        rw [isSheaf_iff_isSheaf_of_type]
        exact Presieve.isSheaf_of_le (yoneda.obj T) AlgebraicGeometry.Scheme.zariskiTopology_le_fppfTopology
          ((isSheaf_iff_isSheaf_of_type _ _).1 (IsAlgebraicSpace.yoneda_obj T).isSheaf)
      apply ((isSheaf_iff_isSheaf_of_type Scheme.zariskiTopology (yoneda.obj T)).1 hSheafT
        (Sieve.ofArrows covE.X covE.f) hcovE_mem).isSeparatedFor.ext
      intro Z g hg
      obtain ⟨i, h, rfl⟩ := hcovE_unpack hg
      have h1 : yoneda.map (h ≫ Sigma.ι Ei i) ≫ aTot ≫ power.hom =
          yoneda.map (h ≫ Sigma.ι Ei i) ≫ yoneda.map (q_tot ≫ u_tot) := by
        rw [Functor.map_comp, Category.assoc, ← Category.assoc (yoneda.map (Sigma.ι Ei i)),
          haTot_ι i, (hai_pb i).w]
        simp only [← Functor.map_comp]
        congr 1
        dsimp only [q_tot, u_tot, E_tot, U_tot]
        rw [Category.assoc, ← Category.assoc (Sigma.ι Ei i), Limits.Sigma.ι_map, Category.assoc,
          Limits.Sigma.ι_comp_desc]
      rw [← yonedaEquiv_map_comp, ← yonedaEquiv_map_comp]
      exact congrArg yonedaEquiv h1
    -- Show `IsPullback aTot (yoneda.map q_tot) power.hom (yoneda.map u_tot)`.
    have haTot_pb : IsPullback aTot (yoneda.map q_tot) power.hom (yoneda.map u_tot) := by
      refine IsPullback.of_isLimit
        (PullbackCone.isLimitAux' (PullbackCone.mk aTot (yoneda.map q_tot) haTot_w) fun s => ?_)
      have hobj : ∀ {Z : Scheme.{u}} (x : s.pt.obj (op Z)),
          ∃! l : Z ⟶ E_tot,
            yoneda.map l ≫ aTot = yonedaEquiv.symm (s.fst.app (op Z) x) ∧
            l ≫ q_tot = s.snd.app (op Z) x := by
        intro Z x
        let g : Z ⟶ U_tot := s.snd.app (op Z) x
        let fZ : yoneda.obj Z ⟶ power.left := yonedaEquiv.symm (s.fst.app (op Z) x)
        have hfg : fZ ≫ power.hom = yoneda.map (g ≫ u_tot) := by
          apply yonedaEquiv.injective
          have hcond := ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op Z)) x
          simpa [fZ, g, yonedaEquiv] using hcond
        let Zi (i : 𝒰.I₀) : Z.Opens := g ⁻¹ᵁ (Sigma.ι 𝒰.X i).opensRange
        have hgi (i : 𝒰.I₀) : ∃ gi : (Zi i : Scheme.{u}) ⟶ 𝒰.X i,
            gi ≫ Sigma.ι 𝒰.X i = (Zi i).ι ≫ g := by
          refine ⟨IsOpenImmersion.lift (Sigma.ι 𝒰.X i) ((Zi i).ι ≫ g) ?_,
            IsOpenImmersion.lift_fac _ _ _⟩
          rintro _ ⟨z, rfl⟩
          exact z.2
        let gi (i : 𝒰.I₀) : (Zi i : Scheme.{u}) ⟶ 𝒰.X i := (hgi i).choose
        have hgi_fac (i : 𝒰.I₀) : gi i ≫ Sigma.ι 𝒰.X i = (Zi i).ι ≫ g := (hgi i).choose_spec
        let li (i : 𝒰.I₀) : (Zi i : Scheme.{u}) ⟶ Ei i :=
          yoneda.preimage ((hai_pb i).lift
            (yoneda.map (Zi i).ι ≫ fZ) (yoneda.map (gi i))
            (by
              rw [Category.assoc, hfg, ← Functor.map_comp, ← Category.assoc, ← hgi_fac i,
                Category.assoc]
              dsimp only [u_tot, U_tot]
              rw [Limits.Sigma.ι_comp_desc, Functor.map_comp]))
        have hli_a (i : 𝒰.I₀) : yoneda.map (li i) ≫ ai_of i = yoneda.map (Zi i).ι ≫ fZ := by
          dsimp only [li]; rw [yoneda.map_preimage, (hai_pb i).lift_fst]
        have hli_q (i : 𝒰.I₀) : li i ≫ qi i = gi i := by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp]; dsimp only [li]; rw [yoneda.map_preimage, (hai_pb i).lift_snd]
        -- Glue `li i ≫ Sigma.ι Ei i : Zi i ⟶ E_tot` on the disjoint open cover `{Zi i}` of `Z`.
        let covZ : Z.OpenCover :=
          { I₀ := 𝒰.I₀
            X := fun i => (Zi i : Scheme.{u})
            f := fun i => (Zi i).ι
            mem₀ := by
              rw [Scheme.presieve₀_mem_precoverage_iff]
              refine ⟨fun z => ?_, fun i => inferInstance⟩
              obtain ⟨i, w, hw⟩ := Scheme.Cover.exists_eq (sigmaOpenCover 𝒰.X) (g z)
              exact ⟨i, ⟨z, ⟨w, hw⟩⟩, rfl⟩ }
        let l : Z ⟶ E_tot := covZ.glueMorphisms (fun i => li i ≫ Sigma.ι Ei i) (fun i k => by
          by_cases hik : i = k
          · subst hik
            have hfst : Limits.pullback.fst (Zi i).ι (Zi i).ι =
                Limits.pullback.snd (Zi i).ι (Zi i).ι := by
              have : Mono (Zi i).ι := inferInstance
              exact (cancel_mono (Zi i).ι).mp Limits.pullback.condition
            rw [hfst]
          · have hEmpty : IsEmpty (Limits.pullback (Zi i).ι (Zi k).ι : Scheme.{u}) := by
              refine ⟨fun w => ?_⟩
              have hpt : g ((Zi i).ι ((Limits.pullback.fst (Zi i).ι (Zi k).ι) w)) =
                  g ((Zi k).ι ((Limits.pullback.snd (Zi i).ι (Zi k).ι) w)) := by
                have hcond : Limits.pullback.fst (Zi i).ι (Zi k).ι ≫ (Zi i).ι =
                    Limits.pullback.snd (Zi i).ι (Zi k).ι ≫ (Zi k).ι := Limits.pullback.condition
                exact congrArg g.base
                  (by simpa [Scheme.Hom.comp_apply] using congrArg (fun φ : _ ⟶ Z => φ.base w) hcond)
              obtain ⟨xi, hxi⟩ := ((Limits.pullback.fst (Zi i).ι (Zi k).ι) w).2
              obtain ⟨xk, hxk⟩ := ((Limits.pullback.snd (Zi i).ι (Zi k).ι) w).2
              obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback xi xk
                (hxi.trans (hpt.trans hxk.symm))
              exact (isEmpty_pullback_sigmaι_of_ne (g := 𝒰.X) hik).false p
            have := hEmpty
            exact isInitialOfIsEmpty.hom_ext _ _)
        have hl_ι (i : 𝒰.I₀) : (Zi i).ι ≫ l = li i ≫ Sigma.ι Ei i :=
          covZ.ι_glueMorphisms _ _ i
        have hl_a : yoneda.map l ≫ aTot = fZ := by
          apply yonedaEquiv.injective
          apply ((isSheaf_iff_isSheaf_of_type Scheme.zariskiTopology power.left).1 hPowerSheaf
            (Sieve.ofArrows covZ.X covZ.f) (Scheme.Cover.mem_grothendieckTopology covZ)).isSeparatedFor.ext
          intro W h hh
          rcases hh with ⟨_, h', _, ⟨i⟩, rfl⟩
          have h1 : yoneda.map (h' ≫ (Zi i).ι) ≫ yoneda.map l ≫ aTot =
              yoneda.map (h' ≫ (Zi i).ι) ≫ fZ := by
            rw [Functor.map_comp, Category.assoc, ← Category.assoc (yoneda.map (Zi i).ι),
              ← Functor.map_comp, hl_ι i, Functor.map_comp, Category.assoc, haTot_ι i, hli_a i,
              Category.assoc]
          rw [← yonedaEquiv_map_comp, ← yonedaEquiv_map_comp]
          exact congrArg yonedaEquiv h1
        have hl_q : l ≫ q_tot = g := by
          apply covZ.hom_ext
          intro i
          dsimp only [q_tot]
          rw [← Category.assoc, hl_ι i, Category.assoc, Limits.Sigma.ι_map, ← Category.assoc,
            hli_q i, hgi_fac i]
        refine ⟨l, ⟨hl_a, hl_q⟩, fun l' ⟨hl'_a, hl'_q⟩ => ?_⟩
        apply covZ.hom_ext
        intro i
        have hl'_range : Set.range ((Zi i).ι ≫ l').base ⊆ Set.range (Sigma.ι Ei i).base := by
          rintro _ ⟨z, rfl⟩
          obtain ⟨k, e, he⟩ := Scheme.Cover.exists_eq (sigmaOpenCover Ei) (l' ((Zi i).ι z))
          change (Sigma.ι Ei k) e = l' ((Zi i).ι z) at he
          have hqeq : Sigma.ι 𝒰.X k (qi k e) = Sigma.ι 𝒰.X i (gi i z) := by
            have h1 : q_tot (Sigma.ι Ei k e) = Sigma.ι 𝒰.X k (qi k e) := by
              have hcomp : Sigma.ι Ei k ≫ q_tot = qi k ≫ Sigma.ι 𝒰.X k := by
                dsimp only [q_tot, E_tot, U_tot]
                exact Limits.Sigma.ι_map qi k
              have hpt := congrArg (fun φ : Ei k ⟶ U_tot => φ.base e) hcomp
              exact hpt
            have h2 : q_tot (l' ((Zi i).ι z)) = g ((Zi i).ι z) := by
              rw [← Scheme.Hom.comp_apply, hl'_q]
            have h3 : g ((Zi i).ι z) = Sigma.ι 𝒰.X i (gi i z) := by
              rw [← Scheme.Hom.comp_apply, ← hgi_fac i, Scheme.Hom.comp_apply]
            rw [← h1, he, h2, h3]
          by_cases hki : k = i
          · subst hki
            exact ⟨e, by simpa [Scheme.Hom.comp_apply] using he⟩
          · obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (qi k e) (gi i z) hqeq
            exact False.elim ((isEmpty_pullback_sigmaι_of_ne (g := 𝒰.X) hki).false p)
        let l'i : (Zi i : Scheme.{u}) ⟶ Ei i :=
          IsOpenImmersion.lift (Sigma.ι Ei i) ((Zi i).ι ≫ l') hl'_range
        have hl'i_fac : l'i ≫ Sigma.ι Ei i = (Zi i).ι ≫ l' :=
          IsOpenImmersion.lift_fac _ _ _
        have hl'i_eq : l'i = li i := by
          apply Functor.map_injective yoneda
          apply (hai_pb i).hom_ext
          · rw [hli_a i, ← haTot_ι i, ← Category.assoc, ← Functor.map_comp, hl'i_fac,
              Functor.map_comp, Category.assoc, hl'_a]
          · rw [← Functor.map_comp, ← Functor.map_comp, hli_q i]
            congr 1
            have : Mono (Sigma.ι 𝒰.X i) := inferInstance
            rw [← cancel_mono (Sigma.ι 𝒰.X i), Category.assoc, ← Limits.Sigma.ι_map,
              ← Category.assoc, hl'i_fac, Category.assoc, hl'_q, hgi_fac i]
        rw [hl_ι i, ← hl'i_fac, hl'i_eq]
      let liftS : s.pt ⟶ yoneda.obj E_tot :=
        { app := fun Z => TypeCat.ofHom fun x => (hobj x).choose
          naturality := fun {Z₁ Z₂} φ => by
            ext x
            change (hobj (s.pt.map φ x)).choose = φ.unop ≫ (hobj x).choose
            symm
            apply (hobj (s.pt.map φ x)).choose_spec.2
            constructor
            · rw [Functor.map_comp, Category.assoc, (hobj x).choose_spec.1.1]
              apply yonedaEquiv.injective
              rw [yonedaEquiv_map_comp]
              simp [yonedaEquiv]
            · rw [Category.assoc, (hobj x).choose_spec.1.2]
              exact (ConcreteCategory.congr_hom (s.snd.naturality φ) x).symm }
      refine ⟨liftS, ?_, ?_, fun {m'} hm₁ hm₂ => ?_⟩
      · ext ⟨Z⟩ x
        simpa [yonedaEquiv, liftS] using congrArg yonedaEquiv (hobj x).choose_spec.1.1
      · ext ⟨Z⟩ x
        exact (hobj x).choose_spec.1.2
      · ext ⟨Z⟩ x
        apply (hobj x).choose_spec.2
        constructor
        · apply yonedaEquiv.injective
          simpa [yonedaEquiv] using ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ (op Z)) x
        · exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ (op Z)) x
    -- Base change of the étale atlas `yoneda.map u_tot` is an étale atlas `aTot`.
    have haTot_et : EtaleAtlas aTot := by
      have hpb_aTot : ∀ {V : Scheme.{u}} (v : yoneda.obj V ⟶ power.left),
          ∃ (W : Scheme.{u}) (w : W ⟶ V) (wE : yoneda.obj W ⟶ yoneda.obj E_tot),
            IsPullback wE (yoneda.map w) aTot v ∧ Etale w ∧ Surjective w := by
        intro V v
        let fV : V ⟶ T := yoneda.preimage (v ≫ power.hom)
        have hfV : yoneda.map fV = v ≫ power.hom := yoneda.map_preimage _
        let W := Limits.pullback u_tot fV
        let w : W ⟶ V := Limits.pullback.snd u_tot fV
        have hpbW : IsPullback (yoneda.map (Limits.pullback.fst u_tot fV)) (yoneda.map w)
            (yoneda.map u_tot) (v ≫ power.hom) := by
          rw [← hfV]
          exact (IsPullback.of_hasPullback u_tot fV).map yoneda
        let wE : yoneda.obj W ⟶ yoneda.obj E_tot :=
          haTot_pb.lift (yoneda.map w ≫ v) (yoneda.map (Limits.pullback.fst u_tot fV))
            (by rw [Category.assoc]; exact hpbW.w.symm)
        have hpb_left : IsPullback wE (yoneda.map w) aTot v := by
          refine IsPullback.of_right ?_ (haTot_pb.lift_fst _ _ _) haTot_pb.flip
          rw [haTot_pb.lift_snd]
          exact hpbW
        have hwEt : Etale w :=
          (inferInstance : MorphismProperty.IsStableUnderBaseChange @Etale).of_isPullback
            (IsPullback.of_hasPullback u_tot fV) hu_et
        have hwSurj : Surjective w :=
          (inferInstance : MorphismProperty.IsStableUnderBaseChange @Surjective).of_isPullback
            (IsPullback.of_hasPullback u_tot fV) hu_surj
        exact ⟨W, w, wE, hpb_left, hwEt, hwSurj⟩
      have haTot_rep : yoneda.relativelyRepresentable aTot := fun V v => by
        obtain ⟨W, w, wE, hpb, _, _⟩ := hpb_aTot v
        exact ⟨W, w, wE, hpb⟩
      refine EtaleAtlas.of_snd haTot_rep (fun {V} v => ?_) (fun {V} v => ?_)
      · obtain ⟨W', w', _, hpb', hwEt', _⟩ := hpb_aTot v
        let eS : haTot_rep.pullback v ≅ W' :=
          yoneda.preimageIso ((haTot_rep.isPullback v).isoIsPullback _ _ hpb')
        have hcomm : eS.hom ≫ w' = haTot_rep.snd v := by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp]
          change yoneda.map (yoneda.preimage _) ≫ yoneda.map w' = _
          rw [yoneda.map_preimage]
          exact (haTot_rep.isPullback v).isoIsPullback_hom_snd _ _ hpb'
        rw [← hcomm]
        exact inferInstance
      · obtain ⟨W', w', _, hpb', _, hwSurj'⟩ := hpb_aTot v
        let eS : haTot_rep.pullback v ≅ W' :=
          yoneda.preimageIso ((haTot_rep.isPullback v).isoIsPullback _ _ hpb')
        have hcomm : eS.hom ≫ w' = haTot_rep.snd v := by
          apply Functor.map_injective yoneda
          rw [Functor.map_comp]
          change yoneda.map (yoneda.preimage _) ≫ yoneda.map w' = _
          rw [yoneda.map_preimage]
          exact (haTot_rep.isPullback v).isoIsPullback_hom_snd _ _ hpb'
        rw [← hcomm]
        exact inferInstance
    have hq_tot_lft : LocallyOfFiniteType q_tot := by
      have hq_tot_sm : SmoothOfRelativeDimension m q_tot := by
        rw [IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension m)
          (sigmaOpenCover Ei)]
        intro i0
        let i : 𝒰.I₀ := i0
        change SmoothOfRelativeDimension m (Sigma.ι Ei i ≫ q_tot)
        dsimp only [q_tot, E_tot, U_tot]
        rw [Limits.Sigma.ι_map]
        have : SmoothOfRelativeDimension m (qi i) := hqi_sm i m
        have : IsOpenImmersion (Sigma.ι 𝒰.X i) := inferInstance
        have : SmoothOfRelativeDimension 0 (Sigma.ι 𝒰.X i) := inferInstance
        have hsm : SmoothOfRelativeDimension (m + 0) (qi i ≫ Sigma.ι 𝒰.X i) := inferInstance
        simpa using hsm
      have : Smooth q_tot := SmoothOfRelativeDimension.smooth m q_tot
      exact inferInstance
    have hpre : yoneda.preimage (aTot ≫ power.hom) = q_tot ≫ u_tot := by
      apply Functor.map_injective yoneda
      rw [yoneda.map_preimage, haTot_w, Functor.map_comp]
    exact ⟨hPowerAlg m, ⟨E_tot, U_tot, q_tot, u_tot, aTot, hq_tot_lft, hu_et, hu_surj, haTot_et,
      haTot_pb⟩, ⟨E_tot, aTot, haTot_et⟩, hpre.symm ▸ hq_sm, hpre.symm ▸ hq_lfp⟩
  -- Assemble the full conclusion.
  refine ⟨HSub.toFunctor, HSub.ι, hH_alg, hOpenH, ⟨𝒰, fun i => ?_⟩, fun m => ?_⟩
  · obtain ⟨bi, hbi⟩ := hb_pb i
    exact ⟨P_of i, a_of i, bi, ha_pb i, hbi, hm_of i⟩
  · dsimp only
    obtain ⟨hPAlg, hPAtlas, π, hπSm, hπLfp⟩ := hPower m
    refine ⟨hPAlg, hPAtlas, fun G k hk => ?_⟩
    obtain ⟨hGAlg, hPull⟩ := openPresheaf_algSpace hPAlg k hk
    obtain ⟨E₀, ι, a₀, hιOpen, ha₀, ha₀_eq⟩ := hPull π
    have hpre : yoneda.preimage (a₀ ≫ k ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom) =
        ι ≫ yoneda.preimage (π.a ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom) := by
      apply Functor.map_injective yoneda
      rw [yoneda.map_preimage, Functor.map_comp, yoneda.map_preimage]
      calc a₀ ≫ k ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom
          = (a₀ ≫ k) ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom := (Category.assoc _ _ _).symm
        _ = (yoneda.map ι ≫ π.a) ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom :=
            congrArg (· ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom) ha₀_eq
        _ = yoneda.map ι ≫ π.a ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom :=
            Category.assoc _ _ _
    have : Etale ι := inferInstance
    have : SmoothOfRelativeDimension m
        (yoneda.preimage (π.a ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom)) := hπSm
    have hSm : SmoothOfRelativeDimension m
        (yoneda.preimage (a₀ ≫ k ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom)) := by
      rw [hpre]
      exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp m ι _
    have hLfp : LocallyOfFinitePresentation
        (yoneda.preimage (a₀ ≫ k ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom)) := by
      have : SmoothOfRelativeDimension m
          (yoneda.preimage (a₀ ≫ k ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom)) := hSm
      have : Smooth (yoneda.preimage (a₀ ≫ k ≫ (∏ᶜ (fun _ : Fin m => smoothCurve)).hom)) :=
        SmoothOfRelativeDimension.smooth m _
      exact inferInstance
    exact ⟨hGAlg, ⟨⟨E₀, a₀, ha₀⟩, hSm⟩, ⟨⟨E₀, a₀, ha₀⟩, hLfp⟩⟩

end HodgeAtoms.Stack
