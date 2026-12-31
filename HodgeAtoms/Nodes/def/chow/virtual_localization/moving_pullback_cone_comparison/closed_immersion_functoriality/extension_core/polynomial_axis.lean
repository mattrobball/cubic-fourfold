module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.deformed_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_chart
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.rees_values
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- A marked deformation with a Cartesian special fibre gives the affine axis chart.
Base pullbacks specialize to scalars and conormal evaluations to symbols. -/
theorem coneSpecialization_polynomialAxis {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    {U : Scheme.{0}} {R : Type} [CommRing R] (i : U ⟶ Spec (.of R))
    [AlgebraicGeometry.IsClosedImmersion i] (b : Spec (.of R) ⟶ Spec B₀)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (J : Ideal R) :
    let T := Spec (.of R)
    let Δ := Scheme.IdealSheafData.deformationSpace i.ker
    let C := (Over.mk i.normalConeToBase).left
    let I := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let O : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    ∀ (s : C ⟶ Δ.left) (_ : IsCanonicalDeformationSpecialFibre i s)
      (a : StackInGroupoids.Hom (schemeStack Δ.left) D.total.X)
      (c : StackInGroupoids.Hom (schemeStack C) D.zero.toStack)
      (_ : IsTwoCartesian a (schemeStackMap (Δ.hom ≫ (𝔸(PUnit.{1}; T) ↘ T))) D.projection.left t)
      (_ : a.vcomp D.parameter = schemeStackMap (Δ.hom ≫ AffineSpace.map PUnit.{1} b))
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap s).vcomp a)))
      (_ : I.map (Scheme.ΓSpecIso (.of R)).hom.hom = J)
      {N : StackInGroupoids.{0}} {Q A : Type} [CommRing Q] [CommRing A]
      (embed : StackInGroupoids.Hom D.zero.toStack N)
      (v : StackInGroupoids.Hom (schemeStack (Spec (.of Q))) N)
      (h : C ⟶ Spec (.of Q)) (_ : IsTwoCartesian c (schemeStackMap h) embed v)
      (CE : ClosedSubstack V.X) (f : R →+* A)
      (_ : ∀ (Y : Scheme.{0}) (y : Y ⟶ T),
        CE.objects.prop ⟨op Y⟩ ((t.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom f) = y)
      (coord : (Q →+* J.AssociatedGraded) → Prop),
      let sec := fun x : ↥(I ^ 1) => i.ker.sectionMk (x : Γ(T, ⊤))
        ((Scheme.IdealSheafData.sections_eq_ideal i.ker O).ge ((pow_one I).le x.property))
      (∀ d : Q →+* J.AssociatedGraded,
        (∀ (y : Q) (r : R), h.appTop ((Scheme.ΓSpecIso (.of Q)).inv y) =
          (i.normalConeToBase ≫ i).appTop ((Scheme.ΓSpecIso (.of R)).inv r) →
          d y = algebraMap R J.AssociatedGraded r) →
        (∀ (y : Q) (x : ↥(I ^ 1)), h.appTop ((Scheme.ΓSpecIso (.of Q)).inv y) =
          normalConeSectionValue i (Over.mk i.normalConeToBase) (𝟙 _)
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
              (i.pullbackSections i.ker.sheaf ⊤ (sec x))) →
          ∃ hx, d y = Ideal.AssociatedGraded.mk J 1 ⟨(Scheme.ΓSpecIso (.of R)).hom x, hx⟩) →
        coord d) →
      let H := extendedReesAlgebra J
      let t := extendedReesAlgebra.param J
      let π := Spec.map (CommRingCat.ofHom (algebraMap R H))
      let σ : Spec (.of J.AssociatedGraded) ⟶ Spec (.of H) := Spec.map (CommRingCat.ofHom (extendedReesAlgebra.symbol J).toRingHom)
      ∃ (u : StackInGroupoids.Hom (schemeStack (Spec (.of H))) D.total.X)
        (_ : IsRepresentableWith (HoldsViaSome @Smooth) u)
        (r : StackInGroupoids.Hom (schemeStack (Spec (.of R))) V.X)
        (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp D.projection.left) ((schemeStackMap π).vcomp r)))
        (p : Spec (.of H) ⟶ 𝔸(PUnit.{1}; (Spec B₀)))
        (_ : u.vcomp D.parameter = schemeStackMap p)
        (_ : p.appTop (AffineSpace.coord (Spec B₀) PUnit.unit) = (Scheme.ΓSpecIso (.of H)).inv t)
        (_ : ∀ (T : Scheme.{0}) (v : T ⟶ Spec (.of R)),
          CE.objects.prop ⟨op T⟩ ((r.app ⟨op T⟩).toFunctor.obj ⟨⟨v⟩⟩) ↔
            ∃ b : T ⟶ Spec (.of A), b ≫ Spec.map (CommRingCat.ofHom f) = v),
        ∃ (c : Q →+* J.AssociatedGraded)
          (g : StackInGroupoids.Hom (schemeStack (Spec (.of J.AssociatedGraded))) D.zero.toStack)
          (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (g.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap σ).vcomp u)))
          (_ : IsTwoCartesian g (schemeStackMap (Spec.map (CommRingCat.ofHom c))) embed v),
            coord c := by
  intro T Δ C I O s hs a c sq hp hc ej N Q A _ _ embed v h cart CE f cut coord sec test H t₀ π σ
  obtain ⟨u, hu, pu, p, ep, et, l, hl, g, hg, lift⟩ :=
    coneSpecialization_reesChart D i b t ht J s hs a c sq hp hc ej
  obtain ⟨d, hd, base, symb⟩ := coneSpecialization_reesValues i (Scheme.ΓSpecIso (.of R)).hom.hom J
    (Ideal.map_le_iff_le_comap.mp ej.le) l.hom hl h
  refine ⟨u, hu, t, pu, p, ep, et, cut, d, g, hg, ?_, test d ?_ symb⟩
  · rw [hd]
    exact lift embed v h cart
  · intro y r e
    refine (base y _ e).trans ?_
    exact congrArg (algebraMap R J.AssociatedGraded)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of R)).inv_hom_id r)

end HodgeAtoms.Stack
