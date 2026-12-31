module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.flat_specialization
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.transported_cone

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.atlas_orders

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pulled_frames
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.change_flat

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.normalized_point
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.length_boundary
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_criteria
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.axis_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_projection
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stable_ranks
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_scalars
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.pair_dimension
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_chart_evaluation
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_edge
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_cut
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.tensor_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.upper_frame_assembly
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_centre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.to_double
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_arrow
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.closed_immersion_twoFibreProductFst
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_axes
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_cover
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_axes_chart
import HodgeAtoms.Nodes.def.stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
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
open Pseudofunctor.CoGrothendieck (map ι)
open scoped TensorProduct
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- A marked smooth product above each point of the normal bundle.
The deformation comparison is chosen before the point so both charts use the same arrow. -/
theorem regularSpecialization_pointChart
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
        (w : let := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
        (s : Fin n → hE.M₁.carrier.val.obj (op W.point)) =>
        IsConormalFrame hX.1 hB.1 E.presentation Q.differential (Q.iso.hom ≫ E.morphism) hE.M₁ b₁ W w s ∧
        IsAffine W.U ∧ IsAffine W.P ∧
        split X.X (normalSheafChartEtaleObject W).object Q.zero
      let Upper := fun (C : RelativeConeEmbeddingChart p'.left) (n : ℕ)
        (v : letI := C.isClosedImmersion; Fin n → Γ(C.i.conormal.obj, ⊤))
        (u : Fin n → (stackFiniteLocallyFree_pullback g.left hE.M₁).carrier.val.obj (op C.point)) =>
        ∃ (W : RelativeConeEmbeddingChart p.left)
          (sq : RelativeChartSquare (g := g.left) (i := j.left) e W C (fun _ => True))
          (w : let := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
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
                  HasMarkedAxes G.embed A₀ B₀ A.toDouble := by
  intro test X' B' g j hX' S V hV π testV P hP a d k F compat CE Q b₀ b₁ hb U V' tV φ R₀ htV hs hf ei
    split Good Upper data G hk D L eq flat C N A₀ B₀
  intro w π' s m
  have hclI := ((isStackRegularClosedImmersionOfCodimension_iff c i.left).mp hi).1
  obtain ⟨θ, charts⟩ := regularSpecialization_pointCentre G hT'.2.1 hclI
  refine ⟨θ, ?_⟩
  intro z
  obtain ⟨cover, upper, cut, testUpper⟩ := data
  have hj := isClosedImmersion_twoFibreProductFst i t hclI
  have hg := isClosedImmersion_twoFibreProductFst i test hclI
  have hw := isClosedImmersion_twoFibreProductFst i testV hclI
  obtain ⟨W,hU,hW,hz,free,⟨intW,⟨C',sq,intC,cl,cart⟩,T₀,t₀,U₀,k₀,j₀,r,⟨er⟩,et₀,closed₀,
    cart₀,aff₀,gen,hgen⟩,n,v,u,good⟩ :=
    regularSpecialization_axisFrame hX hT' hT hB p t i hi E hE hB' p' e cartesian Q b₁ cover
      (stackPointsMap G.bundle.proj z)
  let := W.isClosedImmersion
  let := C'.isClosedImmersion
  let : IsAffine C'.P := isAffine_of_isAffineHom sq.r
  refine (regularSpecialization_frameChartEval hX hB p E hE.presentation.obstructionRanks hE.M₁ hE.M₀
      hE.δ Q b₀ b₁ hb hE.V₁.rank_eq Good (fun _ _ _ _ h => h.1) cover hE.V₁ CE cut W n v u good good.2.2.2).elim fun Ω hstep1 => ?_
  refine hstep1.elim fun hΩ hstep2 => ?_
  refine hstep2.elim fun A hstep3 => ?_
  refine hstep3.elim fun B₁ hstep4 => ?_
  refine hstep4.elim fun hA hstep5 => ?_
  refine hstep5.elim fun hpA hstep6 => ?_
  refine hstep6.elim fun hB₁ hstep7 => ?_
  refine hstep7.elim fun hpB hstep8 => ?_
  refine hstep8.elim fun l hstep9 => ?_
  refine hstep9.elim fun d₀ hstep10 => ?_
  refine hstep10.elim fun u₀ hstep11 => ?_
  refine hstep11.elim fun x hstep12 => ?_
  refine hstep12.elim fun hx hstep13 => ?_
  refine hstep13.elim fun hu hstep14 => ?_
  refine hstep14.elim fun κ hstep15 => ?_
  refine hstep15.elim fun hκ hstep16 => ?_
  refine hstep16.elim fun d' hstep17 => ?_
  refine hstep17.elim fun u' hstep18 => ?_
  refine hstep18.elim fun eps hstep19 => ?_
  refine hstep19.elim fun hd hstep20 => ?_
  refine hstep20.elim fun heu hstep21 => ?_
  refine hstep21.elim fun σ hstep22 => ?_
  refine hstep22.elim fun F₀ hstep23 => ?_
  refine hstep23.elim fun hF hstep24 => ?_
  refine hstep24.elim fun hι hstep25 => ?_
  refine hstep25.elim fun joint hstep26 => ?_
  refine hstep26.elim fun v₀ hstep27 => ?_
  refine hstep27.elim fun eqv hstep28 => ?_
  refine hstep28.elim fun vc hstep29 => ?_
  refine hstep29.elim fun ve hstep30 => ?_
  refine hstep30.elim fun ev hstep31 => ?_
  refine hstep31.elim fun he testF => ?_
  refine (joint).elim fun l₀ hstep1 => ?_
  refine hstep1.elim fun atlas hstep2 => ?_
  refine hstep2.elim fun δ hstep3 => ?_
  refine hstep3.elim fun g₀ hstep4 => ?_
  refine hstep4.elim fun diff hstep5 => ?_
  refine hstep5.elim fun heps hstep6 => ?_
  refine hstep6.elim fun sur hstep7 => ?_
  refine hstep7.elim fun dual hstep8 => ?_
  refine hstep8.elim fun zero hstep9 => ?_
  refine hstep9.elim fun splitσ hg₀ => ?_
  let Ω' : FiniteLocallyFreeSheaf W.U := ⟨Ω.obj,hΩ⟩
  refine (regularSpecialization_pairDimension hB i hclI t hB' hj W sq.r C'.toTarget cart k₀ cart₀ r er
      atlas Ω' δ diff).elim fun centre st0 => ?_
  refine st0.elim fun p₀ st1 => ?_
  refine st1.elim fun x₀ st2 => ?_
  refine st2.elim fun m₀ st3 => ?_
  refine st3.elim fun sm st4 => ?_
  refine st4.elim fun sm₀ st5 => ?_
  refine st5.elim fun hx₀ st6 => ?_
  refine st6.elim fun hy₀ rank => ?_
  let : Smooth p₀ := sm
  let J := W.i.ker.ideal ⟨⊤,isAffineOpen_top W.P⟩
  let R := Γ(W.P, ⊤) ⧸ J
  let D' := Γ(Ω.obj, ⊤)
  let A' := Γ(A, ⊤)
  let B'' := Γ(B₁, ⊤)
  let : Module.Finite Γ(W.U, ⊤) A' := hA
  let : Module.Projective Γ(W.U, ⊤) A' := hpA
  let : Module.Finite Γ(W.U, ⊤) B'' := hB₁
  let : Module.Projective Γ(W.U, ⊤) B'' := hpB
  let := Module.compHom A' κ.toRingHom
  let := Module.compHom B'' κ.toRingHom
  let := Module.compHom D' κ.toRingHom
  let := ((Scheme.ΓSpecIso (.of K)).inv ≫ p₀.appTop).hom.toAlgebra
  have hd₀ : 0 ≤ d := by unfold d a; unfold k at hk; omega
  obtain ⟨z₀,_⟩ := id hz
  have : IsAffine W.point.base := hU
  refine (regularSpecialization_stableRanks hE.M₀ W.point z₀ l₀ (hE.V₀.rank_eq W.point z₀)
      (@free B'' _ _ hB₁ hpB l₀) κ Ω' p₀ _ hy₀ (b := b) (fun y => by rw [Nat.cast_add]; exact rank y)
      (by unfold d a; omega) hd₀).elim fun bb st0 => ?_
  refine st0.elim fun finD st1 => ?_
  refine st1.elim fun projD st2 => ?_
  refine st2.elim fun rankD st3 => ?_
  refine st3.elim fun dim ft => ?_
  refine bb.elim fun basis => ?_
  let Y := (MorphismProperty.Over.forget _ _ W.U).obj
    ((totalSpaceScheme W.U).obj (hE.M₁.pullback W.point))
  let := (Y.hom.appTop.hom.comp κ.toRingHom).toAlgebra
  let : IsAffineHom Y.hom := ((totalSpaceScheme W.U).obj (hE.M₁.pullback W.point)).prop
  let := isAffine_of_isAffineHom Y.hom
  let gen' := r.appTop.hom ∘ gen
  have span : sq.r.ker.ideal ⟨⊤,isAffineOpen_top W.P⟩ = Ideal.span (Set.range gen') := by
    rw [centre, hgen, Ideal.map_span, Set.range_comp]
  have hv : ∀ a, v a = eps (u' (x a)) := fun a => (hu a).trans (heu (x a)).symm
  have above := regularSpecialization_upperFrameAssembly hX hX' hB hB' p p' g j e E
      hE.presentation.obstructionRanks cartesian F.presentation hE.M₁ hE.M₀ hE.δ Q b₀ b₁ hb
      hE.V₁.rank_eq atlas W Ω.obj δ diff hj sq cart (A := A') (B := B'') l l₀ u v x hx p₀ x₀ hx₀ hy₀ gen'
      (fun a => span.ge (Ideal.subset_span (Set.mem_range_self a))) span.le
      (bundleProj hP.1 G.bundle) hg hE.V₁ U tV.left φ.left
      (StackOver.twoFibreProductFst testV i).left R₀ htV hs hf ei CE good upper testUpper
  have more := above κ hκ
      d' u' eps σ F₀ hF hι heps sur hv dual g₀ zero splitσ hg₀ basis
  refine (more v₀ eqv ev he testF).elim fun E₀ hstep1 => ?_
  refine hstep1.elim fun F' hstep2 => ?_
  refine hstep2.elim fun ez hstep3 => ?_
  refine hstep3.elim fun hF' hstep4 => ?_
  refine hstep4.elim fun ef hstep5 => ?_
  refine hstep5.elim fun low up => ?_
  refine (regularSpecialization_bundleArrow hE.V₁ W.point v₀ ev).elim fun aa st0 => ?_
  refine st0.elim fun haa ev' => ?_
  refine (regularSpecialization_chartEdge p.left t W T₀ t₀ r er V hE.V₁.proj testV rfl v₀ aa).elim fun R₀' st0 => ?_
  refine st0.elim fun hR₀ st1 => ?_
  refine st1.elim fun base st2 => ?_
  refine st2.elim fun vT st3 => ?_
  refine st3.elim fun eqV st4 => ?_
  refine st4.elim fun ecc hc => ?_
  refine ecc.elim fun ec => ?_
  let A₀' := MvPolynomial (Fin r₀) Γ(W.P, ⊤)
  let I := sq.r.ker.ideal ⟨⊤,isAffineOpen_top W.P⟩
  let I₀ := I.map (MvPolynomial.C : Γ(W.P, ⊤) →+* A₀')
  let J₀ := J.map MvPolynomial.C ⊔ MvPolynomial.idealOfVars (Fin r₀) Γ(W.P, ⊤)
  let S₀ := SymmetricAlgebra R (A' × D')
  let : Algebra A₀' S₀ :=
    ((algebraMap R S₀).comp ((Ideal.Quotient.mk J).comp MvPolynomial.constantCoeff)).toAlgebra
  let g₁ := (SymmetricAlgebra.lift ((SymmetricAlgebra.ι R (A' × D')).comp
    (LinearMap.inl R A' D'))).comp eqv.symm.toAlgHom
  let r' := Spec.map (CommRingCat.ofHom g₁.toRingHom) ≫ Y.left.isoSpec.inv
  have : Module.Finite R D' := finD
  have : Module.Projective R D' := projD
  have : IsAffine (Over.mk base).left := inferInstanceAs (IsAffine Y.left)
  refine (regularSpecialization_stableChartProjection (Y := Y.left) (D := D') eqv (Ω'.rank z₀) rankD).elim fun ff st0 => ?_
  refine st0.elim fun sm' st1 => ?_
  refine st1.elim fun ig' st2 => ?_
  refine st2.elim fun pr' projection => ?_
  refine (regularSpecialization_pointScalars Y.hom W.i r J κ hκ r₀ g₁).elim fun fb wg => ?_
  have ve' : IsRepresentableWith (HoldsViaSome @Etale) vT.left := eqV.symm ▸ ve
  rw [haa] at ec hc
  rw [← eqV] at ec
  have ea : I₀ = (k₀.ker.ideal ⟨⊤,isAffineOpen_top T₀.left⟩).map
      ((MvPolynomial.C (σ := Fin r₀)).comp r.appTop.hom) := by
    unfold I₀ I
    rw [centre, Ideal.map_map]
  have step := charts (t₀ := t₀) (t := vT) hw (k₀ := k₀) ec ve' et₀ j₀ cart₀
    L flat CE eq (S := S₀) I₀ J₀ _ g₁.toRingHom sq.r p₀ x₀ hx₀ hy₀ r.appTop.hom
    MvPolynomial.C fb rfl centre gen (fun i => hgen.ge (Ideal.subset_span (Set.mem_range_self i)))
    hgen.le ff sm' wg ea F' hF'
  rw [eqV] at step
  let edge : (map p.left).obj W.point ⟶ schemePointObject W.toTarget :=
    (ι B.X.toSchPseudofunctor W.U).map ((W.overTarget.inv.as.app ⟨op W.U⟩).toNatTrans.app ⟨⟨𝟙 W.U⟩⟩) ≫
      (map W.toTarget).map (schemeStackHomT W.U (𝟙 W.U ≫ W.i))
  have Hcentre := step low ((map (p.left.vcomp t.left)).map aa ≫ (map t.left).map edge ≫ R₀') hc
  refine (Hcentre).elim fun H hstep1 => ?_
  refine hstep1.elim fun τ hstep2 => ?_
  refine hstep2.elim fun vH hstep3 => ?_
  refine hstep3.elim fun q hstep4 => ?_
  refine hstep4.elim fun left hstep5 => ?_
  refine hstep5.elim fun p₁ hstep6 => ?_
  refine hstep6.elim fun d₁ hstep7 => ?_
  refine hstep7.elim fun et hstep8 => ?_
  refine hstep8.elim fun sqτ hstep9 => ?_
  refine hstep9.elim fun pb hstep10 => ?_
  refine hstep10.elim fun hd₁ hstep11 => ?_
  refine hstep11.elim fun hp₁ hstep12 => ?_
  refine hstep12.elim fun hx₁ hstep13 => ?_
  refine hstep13.elim fun hl hstep14 => ?_
  refine hstep14.elim fun aD hstep15 => ?_
  refine hstep15.elim fun lD hstep16 => ?_
  refine hstep16.elim fun β hstep17 => ?_
  refine hstep17.elim fun par hstep18 => ?_
  refine hstep18.elim fun pr hstep19 => ?_
  refine hstep19.elim fun term hstep20 => ?_
  refine hstep20.elim fun hβ pt => ?_
  have hj₀ : (RingHom.ker W.i.appTop.hom).map MvPolynomial.C ⊔
      Ideal.span (Set.range MvPolynomial.X) = J₀ := by
    rw [W.i.ker_appTop_eq_ideal_ker]
  let WW : SpecializationFrame G.baseDeformation t p.left hB.1 hE.M₁ :=
    ⟨W,hW,hU,n,v,u,atlas,Ω.obj,Ω.property,δ,diff,T₀,aff₀,t₀.left,U₀,k₀,closed₀,j₀,cart₀,
      r,er,R₀',hR₀,aD,par,lD,pr,term,r₀,I,centre.symm,I₀,J₀,rfl,hj₀⟩
  have Hcover := regularSpecialization_chartCover hE.V₁.proj w W.toSource v₀ τ vc sqτ z (by unfold w; rw [stackPointsMap_vcomp_apply]; exact hz)
  have Hproj := projection vH q _ pb
  have Hright := up d₁ hd₁ p₁ hp₁ ((schemeStackMap q).vcomp τ) hx₁
  rw [regularSpecialization_upperAxisMap_eq] at Hright
  have eval₀ := regularSpecialization_chartEvaluation WW hE.δ hE.V₁ N.X w s θ
    (A := A') (B := B'') l l₀ x hx κ eps hκ heps d' u' σ g₀ sur dual zero splitσ hg₀ hv
  have eval₁ := eval₀ eqv F₀ (fun a => by simpa only [LinearMap.coprod_apply, map_zero,
    add_zero, LinearMap.prod_apply] using! hι (a,0))
    (Ideal.map_le_iff_le_comap.mp le_sup_left) E₀ ez F' ef v₀ aa ev' he
  let : Algebra.FiniteType K A₀' := ft
  have finalChart := regularSpecialization_markedAxes (C := C) (Nstack := N) WW hE.δ hE.V₁
    G.bundle.proj (StackOver.twoFibreProductFst testV i).left s θ F' v₀ aa r' eval₁
    CE hF' low d.toNat (Ω'.rank z₀) dim H τ β vH q hβ pb et
    Hproj.1 Hproj.2.1 Hproj.2.2.1 Hproj.2.2.2 pt
  refine (finalChart G.embed A₀ B₀ z Hcover ⟨left,hl⟩ Hright).elim fun A hA => ?_
  exact ⟨WW,A,good.1,hA⟩
end HodgeAtoms.Stack
