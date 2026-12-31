module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.product_conormal_chart
import Hironaka.Scheme.BlowUp.InverseImage
import StacksFrontier.AlgebraicGeometry.Descent.CounitFlatBaseChange
import StacksFrontier.AlgebraicGeometry.AffineBaseChange.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.LaumonOriginFibreScheme
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Pushout.FlatSectionsDescent

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
open scoped AlgebraicGeometry Polynomial
namespace HodgeAtoms

private theorem productLineChart {A : Type} [CommRing A] {X Y Q : Scheme.{0}}
    {p : Y ⟶ X} {q : Y ⟶ Q} (sq : IsPullback p q (terminal.from X) (terminal.from Q))
    (a : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion a]
    (k : Spec (CommRingCat.of ℤ[X]) ⟶ Q) [IsOpenImmersion k] :
    ∃ b : Spec (CommRingCat.of A[X]) ⟶ Y, IsOpenImmersion b ∧
      b ≫ p = Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* A[X])) ≫ a ∧
      b ≫ q = Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℤ A))) ≫ k := by
  have l := isPullback_SpecMap_of_isPushout _ _ _ _
    (Stacks.EtaleCohomology.isPushout_C_mapRingHom ℤ A)
  let f := Spec.map (CommRingCat.ofHom (algebraMap ℤ A))
  let g := Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* ℤ[X]))
  let u := terminal.from (Spec (CommRingCat.of ℤ))
  have : IsIso u := isIso_of_isTerminal specZIsTerminal terminalIsTerminal u
  let m := pullback.map f g (terminal.from X) (terminal.from Q) a k u
    (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  refine ⟨l.isoPullback.hom ≫ m ≫ sq.isoPullback.inv, inferInstance, ?_, ?_⟩
  · simp only [Category.assoc, sq.isoPullback_inv_fst, m, pullback.map, pullback.lift_fst]
    exact l.isoPullback_hom_fst_assoc a
  · simp only [Category.assoc, sq.isoPullback_inv_snd, m, pullback.map, pullback.lift_snd]
    exact l.isoPullback_hom_snd_assoc k

private theorem productLineValue {B : Type} [CommRing B] {Q : Scheme.{0}}
    (k : Spec (CommRingCat.of ℤ[X]) ⟶ Q) [IsOpenImmersion k]
    (U : Q.Opens) (hk : k.opensRange = U) (r : Γ(Q, U))
    (hkU : ⊤ ≤ k ⁻¹ᵁ U)
    (hr : k.appLE U ⊤ hkU r = (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv Polynomial.X)
    (w : Spec (CommRingCat.of B) ⟶ Q) (hw : ⊤ ≤ w ⁻¹ᵁ U)
    (hw0 : w.appLE U ⊤ hw r = 0) (d : ℤ[X] →+* B) (hd : d Polynomial.X = 0) :
    w = Spec.map (CommRingCat.ofHom d) ≫ k := by
  have hs : Set.range w ⊆ Set.range k := by
    rintro _ ⟨x, rfl⟩
    exact (show w x ∈ k.opensRange by rw [hk]; exact hw (show x ∈ (⊤ : (Spec (CommRingCat.of B)).Opens) from trivial))
  obtain ⟨φ,hφ⟩ := Spec.map_surjective (IsOpenImmersion.lift k w hs)
  have hh : Spec.map φ ≫ k = w := by rw [hφ, IsOpenImmersion.lift_fac]
  have h0 : (Spec.map φ).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv Polynomial.X) = 0 := by
    erw [← hr, ← Stacks.Smooth.appLE_top_top, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom hh _ _ _ hw]
    exact hw0
  have hx : φ.hom Polynomial.X = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv).1
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) Polynomial.X).trans
      (h0.trans (map_zero (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom).symm)
  have he : φ = CommRingCat.ofHom d := by
    apply CommRingCat.hom_ext
    apply Polynomial.ringHom_ext
    · intro n
      have eq : φ.hom.comp Polynomial.C = d.comp Polynomial.C := Subsingleton.elim _ _
      exact RingHom.congr_fun eq n
    · exact hx.trans hd.symm
  rw [← he, hh]

private theorem productLinePullback {Z X C Y A B D : Scheme.{0}} {i : Z ⟶ X} {j : C ⟶ Y}
    {h : C ⟶ Z} [Mono h] {p : Y ⟶ X} (comm : j ≫ p = h ≫ i)
    {a : A ⟶ X} {b : D ⟶ Y} [Mono b] {v : B ⟶ C} [Mono v] {e : B ⟶ A}
    (ha : IsPullback (v ≫ h) e i a) {c : D ⟶ A} (hp : b ≫ p = c ≫ a)
    {d : B ⟶ D} (hd : v ≫ j = d ≫ b) : IsPullback v d j b := by
  have hs (s : PullbackCone j b) : (s.fst ≫ h) ≫ i = (s.snd ≫ c) ≫ a := by
    rw [Category.assoc, ← comm, ← Category.assoc, s.condition, Category.assoc, hp, Category.assoc]
  let l (s : PullbackCone j b) := ha.lift _ _ (hs s)
  have h₁ (s : PullbackCone j b) : l s ≫ v = s.fst := by
    apply (cancel_mono h).mp
    rw [Category.assoc]
    exact ha.lift_fst _ _ _
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hd l h₁ ?_ ?_)
  · intro s
    apply (cancel_mono b).mp
    rw [Category.assoc, ← hd, ← Category.assoc, h₁, s.condition]
  · intro s m hm _
    exact (cancel_mono v).mp (hm.trans (h₁ s).symm)

set_option backward.isDefEq.respectTransparency false in
/-- A coordinate on an affine line chart that vanishes on the centre gives the
complement to the projection map on conormal sheaves. -/
@[blueprint "product_conormal_cover"]
theorem productConormalCover {X Y Q C : Scheme.{0}} (Z : X.IdealSheafData)
    {p : Y ⟶ X} {q : Y ⟶ Q} (sq : IsPullback p q (terminal.from X) (terminal.from Q))
    {j : C ⟶ Y} [IsClosedImmersion j] (e : C ≅ Z.subscheme)
    (comm : j ≫ p = e.hom ≫ Z.subschemeι)
    (k : Spec (CommRingCat.of ℤ[X]) ⟶ Q) [IsOpenImmersion k]
    (U : Q.Opens) (hk : k.opensRange = U) (r : Γ(Q, U))
    (hkU : ⊤ ≤ k ⁻¹ᵁ U)
    (hr : k.appLE U ⊤ hkU r = (Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv Polynomial.X)
    (ht : ⊤ ≤ j ⁻¹ᵁ (q ⁻¹ᵁ U)) (g : Γ(j.ker.sheaf, q ⁻¹ᵁ U))
    (hg : j.ker.sheafι.app _ g = q.app U r) :
    let t := (Scheme.Modules.unitHomEquivTop j.conormal.obj).symm
      (Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSectionsLE j.ker.sheaf _ ⊤ ht g))
    IsIso (biprod.desc (Stack.conormalSquareMap comm) t) := by
  intro t
  let D := biprod.desc (Stack.conormalSquareMap comm) t
  refine Stacks.AlgebraicGeometry.AffineBaseChange.isIso_of_isIso_stalk D fun x => ?_
  obtain ⟨L, y, hy⟩ := Z.subschemeCover.openCover.exists_eq (e.hom x)
  let A := Γ(X, L.1)
  let I := Z.ideal L
  let a := L.2.fromSpec
  let v : Spec (CommRingCat.of (A ⧸ I)) ⟶ C := Z.subschemeCover.f L ≫ e.inv
  have hv : v ≫ e.hom = Z.subschemeCover.f L := by simp [v]
  have hvx : v y = x := by
    change e.inv (Z.subschemeCover.f L y) = x
    change Z.subschemeCover.f L y = e.hom x at hy
    rw [hy, ← Scheme.Hom.comp_apply, e.hom_inv_id]
    rfl
  rw [← hvx]
  refine Stacks.AlgebraicGeometry.VectorBundleCodimensionOne.isIso_stalk_of_isIso_pullback_map v D ?_ y
  obtain ⟨b, hb, hp, hq⟩ := productLineChart sq a k
  let m := Polynomial.mapRingHom (algebraMap ℤ A)
  let d := (Polynomial.aeval (0 : A ⧸ I) : A[X] →ₐ[A] A ⧸ I).toRingHom
  have ha : IsPullback (v ≫ e.hom) (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      Z.subschemeι a := by rw [hv]; exact (Z.isPullback_fromSpec L).flip
  have hw : ⊤ ≤ (v ≫ j ≫ q) ⁻¹ᵁ U := v.preimage_top.ge.trans (Set.preimage_mono ht)
  have hw0 : (v ≫ j ≫ q).appLE U ⊤ hw r = 0 := by
    have hz := (Scheme.Hom.mem_ker_sections_iff j).mp (j.ker.sheafι_app_mem _ g)
    rw [hg] at hz
    have hz' : (j ≫ q).app U r = 0 := hz
    erw [← Scheme.Hom.appLE_comp_appLE v (j ≫ q) U _ ⊤ le_rfl hw,
      Scheme.Hom.appLE_eq_app, ConcreteCategory.comp_apply, hz']
    exact map_zero _
  have hd : v ≫ j = Spec.map (CommRingCat.ofHom d) ≫ b := by
    apply sq.hom_ext
    · rw [Category.assoc, comm, ← Category.assoc, ha.w, Category.assoc, hp, ← Category.assoc,
        ← Spec.map_comp]
      have eq : CommRingCat.ofHom (Polynomial.C : A →+* A[X]) ≫ CommRingCat.ofHom d =
          CommRingCat.ofHom (Ideal.Quotient.mk I) := by
        ext z
        simp [d]
      rw [eq]
    · rw [Category.assoc v j q, Category.assoc (Spec.map _) b q, hq, ← Spec.map_comp_assoc]
      exact productLineValue k U hk r hkU hr _ hw hw0 (d.comp m) (by simp [d, m])
  have hl : b ''ᵁ ⊤ ≤ q ⁻¹ᵁ U := by
    rintro _ ⟨z, _, rfl⟩
    change (b ≫ q) z ∈ U
    rw [hq, ← hk]
    exact ⟨_, rfl⟩
  refine productConormalChart I comm a b v hp ha (productLinePullback comm ha hp hd)
    _ ht g hl ?_
  have hl' : ⊤ ≤ (Spec.map (CommRingCat.ofHom m) ≫ k) ⁻¹ᵁ U :=
    fun z _ => hkU (show Spec.map (CommRingCat.ofHom m) z ∈ (⊤ : (Spec (CommRingCat.of ℤ[X])).Opens) from trivial)
  erw [hg, ← Scheme.Hom.appLE_eq_app q, ← ConcreteCategory.comp_apply,
    Scheme.Hom.appLE_comp_appLE, Stacks.AlgebraicGeometry.Scheme.Hom.appLE_congr_hom hq _ _ _ hl',
    ← Scheme.Hom.appLE_comp_appLE _ k U ⊤ ⊤ hkU le_top, ConcreteCategory.comp_apply, hr,
    Stacks.Smooth.appLE_top_top]
  have hh : (Spec.map (CommRingCat.ofHom m)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℤ[X])).inv Polynomial.X) =
      (Scheme.ΓSpecIso (CommRingCat.of A[X])).inv (m Polynomial.X) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom m)).symm Polynomial.X
  exact hh.trans (congrArg (Scheme.ΓSpecIso (CommRingCat.of A[X])).inv.hom (Polynomial.map_X _))

end HodgeAtoms
