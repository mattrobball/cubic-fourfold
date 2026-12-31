module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frames
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.change_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_atlas
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_support
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.component_eval
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.Chow.FirstChernCapCommute
open IntegralSubstack Order Opposite

attribute [local instance] smallEtaleHasDerivedCategory

/-- The Vistoli boundary for two closed cones given by the conormal
equations of a single presentation and its termwise pullback. -/
theorem regularSpecialization_frameBoundary
    {K : Type} [Field K]
    {X B T' T : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ c : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hT' : IsSeparatedDMFiniteType T')
    (hT : IsSeparatedDMFiniteType T) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (t : StackOver.Hom B T) (i : StackOver.Hom T' T)
    (hi : IsStackRegularClosedImmersionOfCodimension c i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (hB' : SmoothAlgebraicStackOfDimension (StackOver.twoFibreProduct t i) (b - (c : ℤ)))
    (p' : StackOver.Hom
      (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t)
        i)
      (StackOver.twoFibreProduct t i))
    (e : ((StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).left ≫
        p.left : (StackOver.twoFibreProduct (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i).X.toSchPseudofunctor ⟶
        B.X.toSchPseudofunctor) ≅
      p'.left ≫ (StackOver.twoFibreProductFst t i).left)
    (cartesian : IsObstructionBaseChangeSquare p p'
      (StackOver.twoFibreProductFst (@CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t) i)
      (StackOver.twoFibreProductFst t i) e) :
    let test : StackOver.Hom X T := @CategoryStruct.comp _ _ X.toOver B.toOver T.toOver p t
    let X' := StackOver.twoFibreProduct test i
    let B' := StackOver.twoFibreProduct t i
    let g : StackOver.Hom X' X := StackOver.twoFibreProductFst test i
    let j : StackOver.Hom B' B := StackOver.twoFibreProductFst t i
    let hX' : IsSeparatedDMFiniteType X' := twoFibreProduct_dmFiniteType hT' hT hX i test
    let S : Scheme.{0} := Spec (CommRingCat.of K)
    let V : StackOver S := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
    let hV := (hE.bundle_geometry hX hB p E).1
    let π : StackOver.Hom V X := Over.homMk hE.V₁.proj rfl
    let testV : StackOver.Hom V T := @CategoryStruct.comp _ _ V.toOver X.toOver T.toOver π test
    let P := StackOver.twoFibreProduct testV i
    let hP := twoFibreProduct_dmFiniteType hT' hT hV i testV
    let a := b + (r₀ : ℤ) - r₁
    let d := a + (r₁ : ℤ)
    let k := (b - (c : ℤ)) + r₀ - r₁
    ∀ (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1),
      E.IsBaseChangeCompatible F g.left j.left e →
      ∀ (CE : ClosedSubstack V.X)
        (Q : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution))
    (b₀ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale hE.M₀) ≅ Q.zero.dual)
    (b₁ : (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).obj
        (stackFiniteLocallyFree_toEtale hE.M₁) ≅ Q.neg.dual),
      (SheafOfModules.restrictScalars (structureSheafComparison X.X).hom).map
          (stackFiniteLocallyFree_toEtaleMap hE.δ) ≫ b₁.hom =
        b₀.hom ≫ (MonoidalClosed.pre Q.differential).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.X.toSchPseudofunctor))) →
      (∀ (Good : ∀ (c : RelativeConeEmbeddingChart p.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → hE.M₁.carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ c w s)
        (_ : ∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : hE.V₁.total.toSchPseudofunctor.CoGrothendieck),
        CE.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE.δ Good ((Pseudofunctor.CoGrothendieck.map hE.V₁.proj).obj y) (hE.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) →
      ∀ (U : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r₁
        (stackFiniteLocallyFree_pullback g.left hE.M₁)),
      let W : StackOver S := ⟨U.total, U.proj.vcomp X'.toBase⟩
      ∀ (tV : StackOver.Hom W V) (φ : StackOver.Hom W P) (R₀ : ClosedSubstack P.X),
      tV.left.vcomp hE.V₁.proj = U.proj.vcomp g.left →
      (∀ y : U.total.toSchPseudofunctor.CoGrothendieck,
        HEq (hE.V₁.universal.1 (op ((Pseudofunctor.CoGrothendieck.map tV.left).obj y)))
          (U.universal.1 (op y))) →
      φ.left.IsFiberwiseEquiv →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (φ.left.vcomp (StackOver.twoFibreProductFst testV i).left) tV.left) →
      (∀ (Good : ∀ (c : RelativeConeEmbeddingChart p'.left) (n : ℕ)
          (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤))
          (_ : Fin n → (stackFiniteLocallyFree_pullback g.left hE.M₁).carrier.val.obj (op c.point)), Prop)
        (_ : ∀ c n w s, Good c n w s → IsPulledConormalFrame g.left j.left e
          hX.1 hX'.1 hB.1 hB'.1 E.presentation F.presentation Q E.morphism hE.M₁ b₁ c w s)
        (_ : ∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
          ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f → ∃ c n w s, Good c n w s ∧ Nonempty (restrictPoint x f ⟶ c.point))
        (y : U.total.toSchPseudofunctor.CoGrothendieck),
        (R₀.inverseImage φ.left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve (stackFiniteLocallyFree_pullbackMap g.left hE.δ) Good ((Pseudofunctor.CoGrothendieck.map U.proj).obj y) (U.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) →
        ∀ (G : RefinedGysinGeometry i testV c hP) (_hk : 0 ≤ k),
          let D := G.deformation
          ∀ (L : ClosedSubstack D.total.X),
            L.inverseImage (D.zero.openComplement D.total).2.left =
              CE.inverseImage D.openProjection.left →
            IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter) →
            let C := D.zero.toStackOver D.total
            let N := bundleTotalSpace hP.1 G.bundle
            let A₀ := L.inverseImage (D.zero.inclusionOver D.total).left
              let B₀ := R₀.inverseImage (bundleProj hP.1 G.bundle).left
              let z := cyclePushforward G.coneFinite G.normalFinite G.embed G.embedProper d
                  (closedSubstackFundamentalCycle_existsUnique C G.coneFinite A₀ d).exists.choose -
                (closedSubstackFundamentalCycle_existsUnique N G.normalFinite B₀ d).exists.choose
              ∃ (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X),
                (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
                  (m : ℤ) = d + 1) ∧
                let A := fun l => {a : (T : Scheme.{0}) × N.X.toSchPseudofunctor.obj (.mk (op T)) //
                  IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ l}
                ∃ (U : ∀ l, A l → Scheme.{0}) (p : ∀ l (a : A l), U l a ⟶ a.1.1)
                  (v : ∀ l (a : A l), Γ(U l a, ⊤)ˣ),
                  (∀ l a, Etale (p l a)) ∧ (∀ l a, Surjective (p l a)) ∧
                  (∀ l (a b : A l) (g : b.1.1 ⟶ a.1.1),
                    Nonempty (b.1.2 ≅ (N.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a.1.2) →
                    ∀ (Z : Scheme.{0}) (i : Z ⟶ U l b) (j : Z ⟶ U l a),
                    i ≫ p l b ≫ g = j ≫ p l a →
                    Units.map i.appTop.hom.toMonoidHom (v l b) =
                      Units.map j.appTop.hom.toMonoidHom (v l a)) ∧
                  ∀ f : ∀ l, (functionField N.X (ξ l))ˣ,
                    (∀ l (a : A l), (p l a).appTop ((f l).val.1 a) = (v l a).val) →
                    ∀ η : StackPoints N.X, (∃ m : ℕ,
                      @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
                    ∃ (T : Scheme.{0}) (hT : IsLocallyNoetherian T),
                      letI := hT
                      ∃ (u : StackInGroupoids.Hom (schemeStack T) N.X) (x : T),
                        IsRepresentableWith (HoldsViaSome @Etale) u ∧ StackPoints.ofScheme u x = η ∧
                        rationalCyclePointCoefficient η
                          ((rationalCycleBasisComparison N G.normalFinite d).choose z) =
                          ∑ l, w l * (ordAtlas u x (f l).val : ℚ) := by
  classical
  intro test X' B' g j hX' S V hV π testV P hP a d k F hc CE Q b₀ b₁ hb lower U W tV φ R₀
    ht hu he hφ upper G hk D L hL hflat C N A₀ B₀ z
  have criteria := regularSpecialization_chartCriteria hX hB p t i hi E hE p' e cartesian
    hX'.1 hB'.1 F.presentation Q b₁ CE U (R₀.inverseImage φ.left) lower upper
  obtain ⟨H, hH, τ, hτ, hs, n, w, ξ, hξ, orders, units, axes⟩ :=
    regularSpecialization_axisAtlas hX hT' hT hB p t i hi E hE hB' p' e cartesian
      F hc CE Q b₀ b₁ hb U tV φ R₀ ht hu he hφ criteria G hk L hL hflat
  refine regularSpecialization_lengthBoundary G.coneFinite G.normalFinite G.embed G.embedClosed
    G.embedProper A₀ B₀ d τ hτ hs n w ξ hξ orders ?_ ?_
  · intro l ζ E obj
    obtain ⟨s, agree, coeff, supp⟩ := units l
    refine ⟨s, agree, ?_⟩
    intro V i
    have gen := regularSpecialization_genericSupport N G.normalFinite ζ τ hτ hs
    let r := fun y : genericPoints V =>
      Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
        (i.residueFieldMap y.val).hom.toMonoidHom) (s ⟨i y.val, gen y⟩)
    refine ⟨r, ?_, ?_, supp⟩
    · intro y C
      obtain ⟨f, hf, heval⟩ := regularSpecialization_componentEval i y.val (s ⟨i y.val, gen y⟩)
      exact ⟨⟨i y.val, gen y⟩, f, rfl, hf, heval⟩
    · intro z hz
      refine (coeff z hz).trans (finsum_congr fun y => ?_)
      dsimp only
      rw [dite_eq_left (gen y)]
  · intro η hη
    obtain ⟨x, hx, l, r, hl, hr, data⟩ := axes η hη
    refine ⟨x, hx, l, r, hl, hr, ?_⟩
    obtain ⟨X, Z, Y, hint, hn, hnorm, ox, fx, oz, fz, oy, fy, i, hi, p, hp, hfin,
      f, g, S, hS, hsupp, u, v, hu, hv, j, hj, hji, I, hI, dec, q, W, hW, hno,
      e, he, π, hπ, hdom, hcomp, y, hy, left, right, grouped⟩ := data
    have eq := regularSpecialization_normalizedPoint K i p f g S hS hsupp u v hu hv
      j hji q W e π hcomp y hy
    exact (Int.cast_sub l r).symm.trans
      ((congrArg (Int.cast : ℤ → ℚ) ((congrArg₂ (· - ·) left right).trans eq)).trans grouped.symm)

end HodgeAtoms.Stack
