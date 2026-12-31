module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.marked_fibre
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_lift
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.stack_rees
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.rees_cartesian

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

set_option backward.isDefEq.respectTransparency false in
/-- For any smooth affine change of a marked étale deformation chart,
the associated graded of the restricted centre ideal represents the
lower strict fibre, with its canonical map to the original cone. -/
theorem regularSpecialization_deformedChart {B₀ : CommRingCat.{0}} {W V : StackOver (Spec B₀)}
    {w : StackOver.Hom W V} (D : StackDeformationSpace w)
    (L : ClosedSubstack D.total.X) (hD : IsSeparatedDMFiniteType D.total)
    (hfL : IsFlatMorphismDMStacks ((L.inclusionOver D.total).left.vcomp D.parameter))
    (CE : ClosedSubstack V.X)
    (eq : L.inverseImage (D.zero.openComplement D.total).2.left =
      CE.inverseImage D.openProjection.left)
    {U T : Scheme.{0}} [IsAffine T] (i : U ⟶ T)
    [AlgebraicGeometry.IsClosedImmersion i] (b : T ⟶ Spec B₀)
    (t : StackInGroupoids.Hom (schemeStack T) V.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let Δ := Scheme.IdealSheafData.deformationSpace i.ker
    let C := (Over.mk i.normalConeToBase).left
    let I := i.ker.ideal ⟨⊤, isAffineOpen_top T⟩
    let G := Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)
    let O : T.AffineZariskiSite := ⟨⊤, isAffineOpen_top T⟩
    ∀ (s : C ⟶ Δ.left) (_ : IsCanonicalDeformationSpecialFibre i s)
      (a : StackInGroupoids.Hom (schemeStack Δ.left) D.total.X)
      (c : StackInGroupoids.Hom (schemeStack C) D.zero.toStack)
      (_ : IsTwoCartesian a (schemeStackMap (Δ.hom ≫ (𝔸(PUnit.{1}; T) ↘ T))) D.projection.left t)
      (_ : a.vcomp D.parameter = schemeStackMap (Δ.hom ≫ AffineSpace.map PUnit.{1} b))
      (_ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (c.vcomp (D.zero.inclusionOver D.total).left) ((schemeStackMap s).vcomp a)))
      {R A : Type} [CommRing R] [CommRing A] (g : Γ(T, ⊤) →+* R)
      (_ : Smooth (Spec.map (CommRingCat.ofHom g))) (_ : g.Flat)
      (J : Ideal R) (_ : I.map g = J) (hg : I ≤ J.comap g)
      (K : Ideal A) (f : R →+* A) (_ : Function.Surjective f)
      (_ : J.map f = K) (h : J ≤ K.comap f),
      let r := Spec.map (CommRingCat.ofHom g) ≫ T.isoSpec.inv
      let v := (schemeStackMap r).vcomp t
      let ι : Spec (.of K.AssociatedGraded) ⟶ Spec (.of J.AssociatedGraded) :=
        Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map f h))
      (∀ (Y : Scheme.{0}) (y : Y ⟶ Spec (.of R)),
        CE.objects.prop ⟨op Y⟩ ((v.app ⟨op Y⟩).toFunctor.obj ⟨⟨y⟩⟩) ↔
          ∃ z : Y ⟶ Spec (.of A), z ≫ Spec.map (CommRingCat.ofHom f) = y) →
      let F := L.inverseImage (D.zero.inclusionOver D.total).left
      ∃ (l : Spec (.of J.AssociatedGraded) ⟶ C)
        (z : StackInGroupoids.Hom (schemeStack (Spec (.of K.AssociatedGraded))) F.toStack),
        l ≫ normalConeAmbientComparison i =
          Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map g hg)) ≫ G.cover.f O ∧
        IsTwoCartesian z (schemeStackMap ι) (F.inclusionOver (D.zero.toStackOver D.total)).left
          ((schemeStackMap l).vcomp c) := by
  intro Δ C I G O s hs a c sq hp hc R A _ _ g sm fl J ej hg K f hf e h r v ι cut F
  obtain ⟨pb, pt⟩ := regularSpecialization_reesCartesian I J g fl ej
  obtain ⟨q, l, hq, hπ, hpar, hσ, hl⟩ := regularSpecialization_reesLift i b s hs g sm J ej hg pb pt
  obtain ⟨hu, iso, he, hm⟩ := regularSpecialization_stackRees D t ht a c _ _ s sq hp hc q r _ l _ hπ hσ
  obtain ⟨z, hz⟩ := regularSpecialization_markedFibre D L hD hfL CE eq J K f hf e h
    _ hu v iso _ he hpar cut _ hm
  exact ⟨l, z, hl, hz⟩

end HodgeAtoms.Stack
