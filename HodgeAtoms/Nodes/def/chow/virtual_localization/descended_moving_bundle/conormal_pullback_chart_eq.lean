module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_common_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
/-- Comparing through any common smooth chart computes the same transported conormal map. -/
theorem conormalPullback_chart_eq {F X P Z : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {j : StackInGroupoids.Hom P Z} {p : StackInGroupoids.Hom P F} {g : StackInGroupoids.Hom Z X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (c : Cell(P, X; p.vcomp i, j.vcomp g))
    {N : StackFiniteLocallyFreeModule F} {Q : StackConormalSurjection i N}
    {Q' : StackConormalSurjection j (stackFiniteLocallyFree_pullback p N)}
    (hQ : ∀ (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map p).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map g).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
          squareCellComponent p i j g c B.u ≫ (Pseudofunctor.CoGrothendieck.map g).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q'.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback p N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
            conormalCartesianMap sq)
    (hj : Stack.IsClosedImmersion j)
    (d : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ)) (hd : IsDmCartesianChart d)
    [hcl : AlgebraicGeometry.IsClosedImmersion d.schemeMap] :
    let φ : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace d.target.object.V) :=
      ofPresheafHom d.square.1.hom
    let y := schemePointObject (X := ofAlgSpace d.source.object.V) (T := d.source.U)
      (ofPresheafHom d.source.chart.inv.hom)
    let z := schemePointObject (X := ofAlgSpace d.target.object.V) (T := d.target.U)
      (ofPresheafHom d.target.chart.inv.hom)
    let x := (CoGrothendieck.map d.source.object.v).obj y
    ∀ (e : (CoGrothendieck.map φ).obj y ⟶ z) (_ : e.base = d.schemeMap)
      (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (r : x ⟶ B.u) (t : (CoGrothendieck.map d.target.object.v).obj z ⟶ schemePointObject B.t)
      (_ : (CoGrothendieck.map j).map r ≫ B.arrow =
        (squareCellComponent d.source.object.v j φ d.target.object.v d.square.2.symm y ≫
          (CoGrothendieck.map d.target.object.v).map e) ≫ t)
      (sq : IsPullback d.schemeMap r.base t.base B.immersion),
      let N' := stackFiniteLocallyFree_pullback p N
      let qb := (dualPullbackIsoOfIso r.base (N'.pullback B.u) (N'.pullback x)
        (stackFiniteLocallyFree_trans N' r)).inv ≫ (Scheme.Modules.pullback r.base).map (Q'.map B hB) ≫
        @conormalCartesianMap B.u.base d.source.U B.T d.target.U B.immersion d.schemeMap
          r.base t.base B.closed hcl sq
      ∀ (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (u : (CoGrothendieck.map p).obj x ⟶ A.u)
        (v : (CoGrothendieck.map g).obj ((CoGrothendieck.map d.target.object.v).obj z) ⟶ schemePointObject A.t)
        (_ : (CoGrothendieck.map i).map u ≫ A.arrow =
          squareCellComponent p i j g c x ≫ (CoGrothendieck.map g).map
            (squareCellComponent d.source.object.v j φ d.target.object.v d.square.2.symm y ≫
              (CoGrothendieck.map d.target.object.v).map e) ≫ v)
        (sqv : IsPullback d.schemeMap u.base v.base A.immersion),
      qb = (dualPullbackIsoOfIso u.base (N.pullback A.u) (N.pullback ((CoGrothendieck.map p).obj x))
        (stackFiniteLocallyFree_trans N u)).inv ≫
        (Scheme.Modules.pullback u.base).map (Q.map A hA) ≫
        @conormalCartesianMap A.u.base d.source.U A.T d.target.U A.immersion d.schemeMap
          u.base v.base A.closed hcl sqv := by
  intro φ y z x e he B hB r t hrt sq N' qb A hA u v huv sqv
  let dr := squareCellComponent d.source.object.v j φ d.target.object.v d.square.2.symm y ≫
    (CoGrothendieck.map d.target.object.v).map e
  have hdr : dr.base = d.schemeMap := by
    change (squareCellComponent d.source.object.v j φ d.target.object.v d.square.2.symm y).base ≫ e.base = _
    rw [squareCellComponent_base, Category.id_comp]
    exact he
  obtain ⟨B₀, hB₀, r₀, t₀, _, aB, bB, hr₀, sq₀, hab, sqB, _, h₁, h₂⟩ :=
    conormalLiesOver_chartData hj c d hd hcl e he A hA u v huv sqv
  have hcmp := StackConormalSurjection.pullback_eq_of_common_point hj Q' dr hdr
    B B₀ hB hB₀ r t hrt sq r₀ t₀ (hr₀.trans (Category.assoc _ _ _).symm) sq₀
  have hcmp' := conormalLiesOver_qc_eq (Q := Q) (Q₀ := Q') (tX := g) B₀ hB₀ A hA
    r₀ aB bB sqB (hQ B₀ hB₀ A hA aB bB hab sqB) u h₁ d.schemeMap hcl t₀.base sq₀ sqv h₂
  exact hcmp.trans hcmp'

end HodgeAtoms
