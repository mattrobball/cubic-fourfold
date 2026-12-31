module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frames
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.change_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.length_boundary
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_criteria
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_axes
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_overlap
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_family
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.double_atlas
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.def.chow.stack_regular_closed_immersion_codimension.api
public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open _root_.AlgebraicGeometry HodgeAtoms.Chow.FirstChernCapCommute
open IntegralSubstack Order Opposite

open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open HodgeAtoms.doubleExtRees
open Pseudofunctor.CoGrothendieck (map)
open Classical in
/-- Pointwise marked charts give a finite covering and the two strict axes
with their normalized common correction. -/
theorem regularSpecialization_axisOfCharts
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
      let split := fun (X : StackInGroupoids.{0}) (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =>
        let R := structureSheafCommRing X.toSchPseudofunctor
        ∃ (k : ℕ)
          (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ Y.over Z))
          (π : Fin k → (Y.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
          ∑ i, π i ≫ ι i = 𝟙 _
      let Good := fun (W : RelativeConeEmbeddingChart p.left) (n : ℕ)
        (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
        (s : Fin n → hE.M₁.carrier.val.obj (op W.point)) =>
        IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ W w s ∧
        IsAffine W.U ∧ IsAffine W.P ∧
        split X.X (normalSheafChartEtaleObject W).object Q.zero
      let Upper := fun (C : RelativeConeEmbeddingChart p'.left) (n : ℕ)
        (v : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
        (u : Fin n → (stackFiniteLocallyFree_pullback g.left hE.M₁).carrier.val.obj (op C.point)) =>
        ∃ (W : RelativeConeEmbeddingChart p.left)
          (sq : RelativeChartSquare (g := g.left) (i := j.left) e W C (fun _ => True))
          (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
          (s : Fin n → hE.M₁.carrier.val.obj (op W.point)),
          Good W n w s ∧ v = (fun k => sq.conormalSection (w k)) ∧
            u = (fun k => hE.M₁.carrier.val.map sq.pointMap.op (s k))
      (∀ x : X.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ W n w s, Good W n w s ∧ Nonempty (restrictPoint x f ⟶ W.point)) ∧
      (∀ x : X'.X.toSchPseudofunctor.CoGrothendieck, ∃ R ∈ Scheme.fppfTopology x.base,
        ∀ ⦃T : Scheme.{0}⦄ (f : T ⟶ x.base), R f →
          ∃ C n v u, Upper C n v u ∧ Nonempty (restrictPoint x f ⟶ C.point)) ∧
      (∀ (y : hE.V₁.total.toSchPseudofunctor.CoGrothendieck),
        CE.objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve hE.δ Good ((Pseudofunctor.CoGrothendieck.map hE.V₁.proj).obj y) (hE.V₁.universal.1 (op y)) ∈
            Scheme.fppfTopology y.base) ∧
      (∀ (y : U.total.toSchPseudofunctor.CoGrothendieck),
        (R₀.inverseImage φ.left).objects.prop ⟨op y.base⟩ y.fiber ↔
          conePointSieve (stackFiniteLocallyFree_pullbackMap g.left hE.δ) Upper ((Pseudofunctor.CoGrothendieck.map U.proj).obj y) (U.universal.1 (op y)) ∈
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
              (
                let w := G.bundle.proj.vcomp (StackOver.twoFibreProductFst testV i).left
                let π' := w.vcomp hE.V₁.proj
                let s := G.toOriginalCone.left.vcomp
                  (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left
                let m := fun y => hE.V₁.universal.1 (op ((map w).obj y))
                ∃ θ : ∀ y : N.X.toSchPseudofunctor.CoGrothendieck,
                  (map G.baseDeformation.projection.left).obj ((map s).obj y) ⟶
                    (map t.left).obj ((map p.left).obj ((map π').obj y)),
                ∀ z : StackPoints N.X,
                  ∃ (W : SpecializationFrame G.baseDeformation t p.left hB.1 hE.M₁)
                    (A : MarkedSpecializationChart hE.δ π' (CE.inverseImage w) m (map s).obj θ d.toNat W),
                    IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism)
                      hE.M₁ b₁ W.W W.w W.s ∧ z ∈ Set.range (StackPoints.ofScheme A.τ) ∧
                    HasMarkedAxes G.embed A₀ B₀ A.toDouble) →
              ∃ (H : Scheme.{0}) (_ : IsNoetherian H)
                (τ : StackInGroupoids.Hom (schemeStack H) N.X)
                (_ : IsRepresentableWith (HoldsViaSome @Etale) τ)
                (_ : IsRepresentableWith (HoldsViaSome @Surjective) τ)
                (n : ℕ) (w : Fin n → ℚ) (ξ : Fin n → StackPoints N.X),
              (∀ l, ∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) (ξ l) = m ∧
                (m : ℤ) = d + 1) ∧
              ∃ (D : Fin n → H → ℤ),
                (∀ l, let ξ := ξ l
                  let E := {x : H | StackPoints.ofScheme τ x = ξ}
                  let obj := fun {T : Scheme.{0}} (g : T ⟶ H) => (τ.app (.mk (op T))).toFunctor.obj
                    (show ULift.{1} (Discrete (T ⟶ H)) from ⟨⟨g⟩⟩)
                  ∃ s : ∀ x : E, (H.residueField x.val)ˣ,
                    let w := fun x : E => (Scheme.ΓSpecIso (H.residueField x.val)).inv (s x).val
                    (∀ (L : Type) [Field L] (x y : E) (i : Spec (.of L) ⟶ Spec (H.residueField x.val))
                      (j : Spec (.of L) ⟶ Spec (H.residueField y.val)),
                      Nonempty (obj (i ≫ H.fromSpecResidueField x.val) ≅ obj (j ≫ H.fromSpecResidueField y.val)) →
                      i.appTop (w x) = j.appTop (w y)) ∧
                    let V := reducedClosedSubscheme (ordAtlasSupport ξ τ)
                    let i : V ⟶ H := reducedClosedSubschemeι (ordAtlasSupport ξ τ)
                    letI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian i
                    letI : ∀ y : V, IsLocallyNoetherian (cycleComponent V y) :=
                      fun y => LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι V y)
                    (∀ z : V, coheight z = 1 → D l (i z) = ∑ᶠ y : genericPoints V,
                      let u := if h : StackPoints.ofScheme τ (i y.val) = ξ then s ⟨i y.val,h⟩ else 1
                      let r := Units.map ((cycleComponentFunctionFieldEquiv y.val).toMonoidHom.comp
                        (i.residueFieldMap y.val).hom.toMonoidHom) u
                      AlgebraicCycle.map (cycleComponentι V y.val ≫ i) height height
                        (AlgebraicCycle.div r) (i z)) ∧
                    (∀ x : H, D l x ≠ 0 → ∃ z : V, i z = x ∧ coheight z = 1)) ∧
                ∀ η : StackPoints N.X, (∃ m : ℕ,
                  @height _ (specializationPreorder (StackPoints N.X)) η = m ∧ (m : ℤ) = d) →
                  ∃ x : H, StackPoints.ofScheme τ x = η ∧
                    let e : StackOver.Hom N N := 𝟙 N.toOver
                    ∃ l r : ℤ, ((η ∉ stackPointsMap G.embed.left '' Set.range A₀.pointsMap ∧ l = 0) ∨
                  ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
                    (u : StackInGroupoids.Hom (schemeStack A) A₀.toStack)
                    (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
                    (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
                    (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
                    (a : A) (_ : a ∈ genericPoints A),
                    letI := hA
                    let ξ := StackPoints.ofScheme (u.vcomp (A₀.inclusionOver C).left) a
                    (∃ m : ℕ, @height _ (specializationPreorder (StackPoints C.X)) ξ = m ∧ (m : ℤ) = d) ∧
                    stackPointsMap G.embed.left ξ = η ∧
                    l = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ)) ∧
                      ((η ∉ stackPointsMap e.left '' Set.range B₀.pointsMap ∧ r = 0) ∨
                  ∃ (A : Scheme.{0}) (hA : IsLocallyNoetherian A)
                    (u : StackInGroupoids.Hom (schemeStack A) B₀.toStack)
                    (aK : A ⟶ Spec (.of K)) (_ : LocallyOfFiniteType aK)
                    (_ : IsRepresentableWith (HoldsViaSome @Etale) u)
                    (_ : IsRepresentableWith (HoldsViaSome @Surjective) u)
                    (a : A) (_ : a ∈ genericPoints A),
                    letI := hA
                    let ξ := StackPoints.ofScheme (u.vcomp (B₀.inclusionOver N).left) a
                    (∃ m : ℕ, @height _ (specializationPreorder (StackPoints N.X)) ξ = m ∧ (m : ℤ) = d) ∧
                    stackPointsMap e.left ξ = η ∧
                    r = (SchemeFundamentalCyclePreparation.genericComponentLengthCycle A a : ℤ)) ∧
                      let target := ∑ j, w j * (D j x : ℚ)
                      let rightLength := r
                      ∃ (X Z Y : Scheme.{0})
                        (_ : AlgebraicGeometry.IsIntegral X) (_ : IsLocallyNoetherian X) (_ : IsNormalScheme X)
                        (_ : X.Over (Spec (.of K))) (_ : LocallyOfFiniteType (X ↘ Spec (.of K)))
                        (_ : Z.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Z ↘ Spec (.of K)))
                        (_ : Y.Over (Spec (.of K))) (_ : LocallyOfFiniteType (Y ↘ Spec (.of K)))
                        (i : Z ⟶ X) (_ : AlgebraicGeometry.IsClosedImmersion i)
                        (p : Z ⟶ Y) (_ : p.IsOver (Spec (.of K))) (_ : IsFinite p)
                        (f g : X.functionFieldˣ) (S : Finset X) (hS : ∀ y ∈ S, Order.coheight y = 1)
                        (hsupp : ∀ y : X,
                          (X.ord (f : X.functionField) y ≠ 0 ∨ X.ord (g : X.functionField) y ≠ 0) → y ∈ S)
                        (u v : ∀ y : S, (X.presheaf.stalk y.1)ˣ)
                        (hu : ∀ y : S, X.ord (f : X.functionField) y.1 = 0 →
                          algebraMap (X.presheaf.stalk y.1) X.functionField (u y).val = f)
                        (hv : ∀ y : S, X.ord (g : X.functionField) y.1 = 0 →
                          algebraMap (X.presheaf.stalk y.1) X.functionField (v y).val = g),
                        let a := fun y : S => X.ord (f : X.functionField) y.1
                        let b := fun y : S => X.ord (g : X.functionField) y.1
                        let shared := fun y : S => a y ≠ 0 ∧ b y ≠ 0
                        let J := {y : S // shared y}
                        let V := fun y : J => cycleComponent X y.val.val
                        let t := fun y : J => tameResidue X y.val.val (hS _ y.val.property) f g
                        ∃ (j : ∀ y : J, V y ⟶ Z) (_ : ∀ y, AlgebraicGeometry.IsClosedImmersion (j y)),
                          (∀ y, j y ≫ i = cycleComponentι X y.val.val) ∧
                          ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (q : J → I)
                            (W : I → Scheme.{0}) (_ : ∀ y, AlgebraicGeometry.IsIntegral (W y))
                            (_ : ∀ y, IsLocallyNoetherian (W y))
                            (e : ∀ y, W y ⟶ Y) (_ : ∀ y, AlgebraicGeometry.IsClosedImmersion (e y))
                            (π : ∀ y, V y ⟶ W (q y)) (_ : ∀ y, IsFinite (π y)) (_ : ∀ y, IsDominant (π y)),
                          (∀ y, π y ≫ e (q y) = j y ≫ p) ∧
                          let N := fun y : J =>
                            letI : Algebra (W (q y)).functionField (V y).functionField :=
                              (π y).functionFieldMap.hom.toAlgebra
                            Units.map (Algebra.norm (W (q y)).functionField :
                              (V y).functionField →* (W (q y)).functionField) (t y)
                          let r := fun l (y : {y // q y = l}) =>
                            (show (W l).functionFieldˣ from y.property ▸ N y.val)
                          let res := fun y : S => Units.map
                            ((cycleComponentFunctionFieldEquiv y.1).toMonoidHom.comp (X.residue y.1).hom.toMonoidHom)
                          let div := fun (z : Z) (y : S) (r : (cycleComponent X y.1).functionFieldˣ) =>
                            haveI : IsLocallyNoetherian (cycleComponent X y.1) :=
                              LocallyOfFiniteType.isLocallyNoetherian (cycleComponentι X y.1)
                            AlgebraicCycle.map (cycleComponentι X y.1) height height (AlgebraicCycle.div r) (i z)
                          ∃ x : Y, (∀ z : Z, p z = x → Order.coheight (i z) = 2) ∧
                            let fibre := (p.finite_preimage_singleton x).toFinset
                            l = (∑ y : S, if a y = 0 then b y *
                              ∑ z ∈ fibre, div z y (res y (u y)) * (p.residueDegree z : ℤ) else 0) ∧
                            rightLength = (∑ y : S, if b y = 0 then a y *
                              ∑ z ∈ fibre, div z y (res y (v y)) * (p.residueDegree z : ℤ) else 0) ∧
                            target = ((
                            ∑ l, (AlgebraicCycle.map (e l) height height
                                (AlgebraicCycle.div (∏ y, r l y))) x : ℤ) : ℚ) := by
  intro test X' B' g j hX' S V hV π testV P hP a d k F _ CE Q b₀ b₁ hb U W tV φ R₀
    _ _ _ _ split Good Upper _ G hk D L _ _ C N A₀ B₀ charts
  let w := G.bundle.proj.vcomp (StackOver.twoFibreProductFst testV i).left
  let π' := w.vcomp hE.V₁.proj
  let s := G.toOriginalCone.left.vcomp
    (G.baseDeformation.zero.inclusionOver G.baseDeformation.total).left
  let m := fun y => hE.V₁.universal.1 (op ((map w).obj y))
  have hj := isClosedImmersion_twoFibreProductFst i t ((isStackRegularClosedImmersionOfCodimension_iff c i.left).mp hi).1
  have hd : 0 ≤ d := by
    unfold d a
    unfold k at hk
    omega
  have fam := regularSpecialization_chartFamily hX hB p E hE.M₁ hE.M₀ hE.δ Q b₀ b₁ hb
    (D := G.baseDeformation) hj N G.normalFinite π' (CE.inverseImage w) m (map s).obj d.toNat
    (HasMarkedAxes G.embed A₀ B₀) charts
  obtain ⟨n,J,cover,axes,Z,sat,overlap⟩ := fam
  exact regularSpecialization_doubleAtlas C N G.coneFinite G.normalFinite G.embed G.embedClosed
    G.embedProper A₀ B₀ d hd J cover Z sat
    (fun l => (axes l).1) (fun l => (axes l).2) overlap
end HodgeAtoms.Stack
