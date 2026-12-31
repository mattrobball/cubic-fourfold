module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_functor_iso_of_vcomp_incl_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.closed_substack_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso

/-!
# Integral closed substacks contained in a closed substack descend to it

The scheme-theoretic inverse image of an integral closed substack `ζ` of a stack `Y` over a
field along the inclusion of a closed substack `Z ≤ Y.X` containing `ζ` is an integral closed
substack of the closed substack `Z`, equivalent to `ζ` over `Y`, with the same dimension. This
is the descent step used to pass an integral closed substack of `Y` contained in `Z` to one of
the closed substack `Z`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

/-- The two lifts between an integral closed substack `ζ` of a stack `Y` over a field
contained in a closed substack `Z`, and the scheme-theoretic inverse image of `ζ` along the
inclusion of `Z` in `Y`, with their fibrewise-equivalence and composite data. -/
theorem exists_vcomp_equiv_inverseImage_of_le
    {Y : StackOver (Spec (CommRingCat.of K))}
    (Z : ClosedSubstack Y.X)
    (ζ : IntegralClosedSubstack Y) (hζle : ζ.W ≤ Z) :
    ∃ (σl : StackInGroupoids.Hom ζ.W.toStack
        (ζ.W.inverseImage (Z.inclusionOver Y).left).toStack)
      (τl : StackInGroupoids.Hom
        (ζ.W.inverseImage (Z.inclusionOver Y).left).toStack ζ.W.toStack)
      (φ : StackInGroupoids.Hom ζ.W.toStack Z.toStack),
      σl.IsFiberwiseEquiv ∧ τl.IsFiberwiseEquiv ∧
      Pseudofunctor.StrongTrans.vcomp σl
          ((ζ.W.inverseImage (Z.inclusionOver Y).left).inclusionOver
            (Z.toStackOver Y)).left = φ ∧
      Pseudofunctor.StrongTrans.vcomp φ (Z.inclusionOver Y).left =
        (ζ.W.inclusionOver Y).left ∧
      Pseudofunctor.StrongTrans.vcomp τl (ζ.W.inclusionOver Y).left =
        Pseudofunctor.StrongTrans.vcomp
          ((ζ.W.inverseImage (Z.inclusionOver Y).left).inclusionOver
            (Z.toStackOver Y)).left
          (Z.inclusionOver Y).left ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((σl.vcomp τl).vcomp (ζ.W.inclusionOver Y).left)
        ((Pseudofunctor.StrongTrans.id _).vcomp (ζ.W.inclusionOver Y).left)) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((τl.vcomp σl).vcomp
          ((ζ.W.inverseImage (Z.inclusionOver Y).left).inclusionOver
            (Z.toStackOver Y)).left)
        ((Pseudofunctor.StrongTrans.id _).vcomp
          ((ζ.W.inverseImage (Z.inclusionOver Y).left).inclusionOver
            (Z.toStackOver Y)).left)) := by
  classical
  have hmemφ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : ζ.W.toStack.toSchPseudofunctor.obj T),
      Z.objects.prop T (((ζ.W.inclusionOver Y).left.app T).toFunctor.obj x) := by
    intro T x
    exact (ClosedSubstack.le_iff.mp hζle) T _ x.property
  let φ := Z.lift (ζ.W.inclusionOver Y).left hmemφ
  have hφ2 : φ.vcomp (Z.inclusionOver Y).left =
      (ζ.W.inclusionOver Y).left :=
    ClosedSubstack.lift_comp_inclusion Z (ζ.W.inclusionOver Y).left hmemφ
  let wW : ClosedSubstack (Z.toStackOver Y).X :=
    ζ.W.inverseImage (Z.inclusionOver Y).left
  have hmemσ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : ζ.W.toStack.toSchPseudofunctor.obj T),
      wW.objects.prop T (((φ.app T).toFunctor.obj x)) := by
    intro T x
    show (ζ.W.inverseImage (Z.inclusionOver Y).left).objects.prop T
      (((φ.app T).toFunctor.obj x))
    rw [ClosedSubstack.mem_inverseImage_iff]
    have hobj : ((Z.inclusionOver Y).left.app T).toFunctor.obj
          (((φ.app T).toFunctor.obj x)) =
        ((ζ.W.inclusionOver Y).left.app T).toFunctor.obj x :=
      congrArg (fun ψ : StackInGroupoids.Hom ζ.W.toStack Y.X =>
        ((ψ.app T).toFunctor.obj x)) hφ2
    rw [hobj]
    exact x.property
  let σl := wW.lift φ hmemσ
  have hs1 : σl.vcomp (wW.inclusionOver (Z.toStackOver Y)).left = φ :=
    ClosedSubstack.lift_comp_inclusion wW φ hmemσ
  have hmemτ : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : wW.toStack.toSchPseudofunctor.obj T),
      ζ.W.objects.prop T
        ((((wW.inclusionOver (Z.toStackOver Y)).left.vcomp
          (Z.inclusionOver Y).left).app T).toFunctor.obj x) := by
    intro T x
    exact (ClosedSubstack.mem_inverseImage_iff ζ.W
      (Z.inclusionOver Y).left T _).mp x.property
  let τl := ζ.W.lift
    (((wW.inclusionOver (Z.toStackOver Y)).left).vcomp
      (Z.inclusionOver Y).left) hmemτ
  have hτ : τl.vcomp (ζ.W.inclusionOver Y).left =
      ((wW.inclusionOver (Z.toStackOver Y)).left).vcomp
        (Z.inclusionOver Y).left :=
    ClosedSubstack.lift_comp_inclusion ζ.W _ hmemτ
  have hassoc : ∀ {A₁ A₂ A₃ A₄ : StackInGroupoids.{u}}
      (f : A₁.toSchPseudofunctor.StrongTrans A₂.toSchPseudofunctor)
      (g : A₂.toSchPseudofunctor.StrongTrans A₃.toSchPseudofunctor)
      (k : A₃.toSchPseudofunctor.StrongTrans A₄.toSchPseudofunctor),
      f.vcomp (g.vcomp k) = (f.vcomp g).vcomp k := by
    intro A₁ A₂ A₃ A₄ f g k
    cases f; cases g; cases k
    simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
      Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
      Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
    congr 1
    funext a b m
    apply Iso.ext
    ext x
    simp
  have hστeq : (σl.vcomp τl).vcomp (ζ.W.inclusionOver Y).left =
      (ζ.W.inclusionOver Y).left := by
    calc (σl.vcomp τl).vcomp (ζ.W.inclusionOver Y).left
        = σl.vcomp (τl.vcomp (ζ.W.inclusionOver Y).left) := (hassoc σl τl _).symm
      _ = σl.vcomp (((wW.inclusionOver (Z.toStackOver Y)).left).vcomp
            (Z.inclusionOver Y).left) := by rw [hτ]
      _ = (σl.vcomp (wW.inclusionOver (Z.toStackOver Y)).left).vcomp
            (Z.inclusionOver Y).left := hassoc σl _ _
      _ = φ.vcomp (Z.inclusionOver Y).left := by rw [hs1]
      _ = (ζ.W.inclusionOver Y).left := hφ2
  have hτσφ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (τl.vcomp φ)
      ((wW.inclusionOver (Z.toStackOver Y)).left)) := by
    apply nonempty_iso_of_vcomp_inclusion_iso Z
    refine ⟨eqToIso ?_⟩
    calc (τl.vcomp φ).vcomp (Z.inclusionOver Y).left
        = τl.vcomp (φ.vcomp (Z.inclusionOver Y).left) :=
          (hassoc τl φ _).symm
      _ = τl.vcomp (ζ.W.inclusionOver Y).left := by rw [hφ2]
      _ = ((wW.inclusionOver (Z.toStackOver Y)).left).vcomp
            (Z.inclusionOver Y).left := hτ
  have hτσ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((τl.vcomp σl).vcomp (wW.inclusionOver (Z.toStackOver Y)).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp
        (wW.inclusionOver (Z.toStackOver Y)).left)) := by
    letI : Category (Pseudofunctor.StrongTrans wW.toStack.toSchPseudofunctor
        (Z.toStackOver Y).X.toSchPseudofunctor) :=
      Pseudofunctor.StrongTrans.homCategory
    refine ⟨?_⟩
    exact (@CategoryTheory.Bicategory.associator SchPseudofunctor.{u} _ _ _ _ _
        τl σl (wW.inclusionOver (Z.toStackOver Y)).left) ≪≫
      (@CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{u} _ _ _ _
        τl _ _ (eqToIso hs1)) ≪≫
      hτσφ.some ≪≫
      (@CategoryTheory.Bicategory.leftUnitor SchPseudofunctor.{u} _ _ _
        (wW.inclusionOver (Z.toStackOver Y)).left).symm
  have hστ : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((σl.vcomp τl).vcomp (ζ.W.inclusionOver Y).left)
      ((Pseudofunctor.StrongTrans.id _).vcomp (ζ.W.inclusionOver Y).left)) :=
    ⟨(eqToIso hστeq) ≪≫ (@CategoryTheory.Bicategory.leftUnitor SchPseudofunctor.{u} _ _ _
      (ζ.W.inclusionOver Y).left).symm⟩
  have hσEquiv : σl.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff σl).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso ζ.W hστ T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso wW hτσ T
      exact Functor.IsEquivalence.mk' (τl.app ⟨op T⟩).toFunctor η1.symm η2
  have hτEquiv : τl.IsFiberwiseEquiv :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.isFiberwiseEquiv_iff τl).mpr fun T => by
      obtain ⟨η1⟩ := nonempty_functorIso_of_vcomp_incl_iso ζ.W hστ T
      obtain ⟨η2⟩ := nonempty_functorIso_of_vcomp_incl_iso wW hτσ T
      exact Functor.IsEquivalence.mk' (σl.app ⟨op T⟩).toFunctor η2.symm η1
  exact ⟨σl, τl, φ, hσEquiv, hτEquiv, hs1, hφ2, hτ, hστ, hτσ⟩

/-- The integral closed substack of the closed substack `Z` descended from an integral closed
substack `ζ` of the stack `Y` contained in `Z`: the scheme-theoretic inverse image along the
inclusion of `Z`, with the fibrewise equivalences to `ζ` and the same dimension. -/
theorem exists_integralClosedSubstack_of_inverseImage_of_le
    {Y : StackOver (Spec (CommRingCat.of K))}
    (hY : IsSeparatedDMFiniteType Y)
    (Z : ClosedSubstack Y.X)
    (ζ : IntegralClosedSubstack Y) (hζle : ζ.W ≤ Z) :
    ∃ (w : IntegralClosedSubstack (Z.toStackOver Y))
      (σ : StackOver.Hom (ζ.W.toStackOver Y)
        (w.W.toStackOver (Z.toStackOver Y)))
      (τ : StackOver.Hom (w.W.toStackOver (Z.toStackOver Y))
        (ζ.W.toStackOver Y))
      (φ : StackInGroupoids.Hom ζ.W.toStack Z.toStack),
      w.W = ζ.W.inverseImage (Z.inclusionOver Y).left ∧
      σ.left.IsFiberwiseEquiv ∧ τ.left.IsFiberwiseEquiv ∧
      Pseudofunctor.StrongTrans.vcomp σ.left
          (w.W.inclusionOver (Z.toStackOver Y)).left = φ ∧
      Pseudofunctor.StrongTrans.vcomp φ (Z.inclusionOver Y).left =
        (ζ.W.inclusionOver Y).left ∧
      Pseudofunctor.StrongTrans.vcomp τ.left (ζ.W.inclusionOver Y).left =
        Pseudofunctor.StrongTrans.vcomp
          (w.W.inclusionOver (Z.toStackOver Y)).left
          (Z.inclusionOver Y).left ∧
      w.dimension = ζ.dimension := by
  classical
  have hZ : IsSeparatedDMFiniteType (Z.toStackOver Y) :=
    isSeparatedDMFiniteType_closedSubstack Y hY Z
  obtain ⟨σl, τl, φ, hσEquiv, hτEquiv, hs1, hφ2, hτ, hστ, hτσ⟩ :=
    exists_vcomp_equiv_inverseImage_of_le Z ζ hζle
  let wW : ClosedSubstack (Z.toStackOver Y).X := ζ.W.inverseImage (Z.inclusionOver Y).left
  have hσE : IsRepresentableWith (HoldsViaSome @Etale) σl :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Etale)
      (fun _ => inferInstance) σl hσEquiv
  have hσS : IsRepresentableWith (HoldsViaSome @Surjective) σl :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Surjective)
      (fun _ => inferInstance) σl hσEquiv
  have hτE : IsRepresentableWith (HoldsViaSome @Etale) τl :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Etale)
      (fun _ => inferInstance) τl hτEquiv
  have hτS : IsRepresentableWith (HoldsViaSome @Surjective) τl :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Surjective)
      (fun _ => inferInstance) τl hτEquiv
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ζ.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology ζ.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points wW.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology wW.toStack
  obtain ⟨σbar, hσbar_cont, hσbar_mk⟩ := exists_continuous_points_map_mk σl
  obtain ⟨τbar, hτbar_cont, hτbar_mk⟩ := exists_continuous_points_map_mk τl
  have hστpt : ∀ q : dmFiniteTypeProperStacks.points wW.toStack,
      σbar (τbar q) = q := by
    intro q
    induction q using Quot.ind with
    | mk b =>
      obtain ⟨η⟩ := nonempty_functorIso_of_vcomp_incl_iso wW hτσ b.S
      calc σbar (τbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩))
          = Quot.mk _ ⟨b.S, b.isSpecOfField,
              (σl.app ⟨op b.S⟩).toFunctor.obj ((τl.app ⟨op b.S⟩).toFunctor.obj b.x)⟩ :=
            (congrArg σbar (hτbar_mk b)).trans
              (hσbar_mk ⟨b.S, b.isSpecOfField, (τl.app ⟨op b.S⟩).toFunctor.obj b.x⟩)
        _ = Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩ := by
            refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (wW.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _ ≪≫
              (η.app b.x) ≪≫
              ((Cat.Hom.toNatIso (wW.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _).symm
  have hτσpt : ∀ q : dmFiniteTypeProperStacks.points ζ.W.toStack,
      τbar (σbar q) = q := by
    intro q
    induction q using Quot.ind with
    | mk b =>
      obtain ⟨η⟩ := nonempty_functorIso_of_vcomp_incl_iso ζ.W hστ b.S
      calc τbar (σbar (Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩))
          = Quot.mk _ ⟨b.S, b.isSpecOfField,
              (τl.app ⟨op b.S⟩).toFunctor.obj ((σl.app ⟨op b.S⟩).toFunctor.obj b.x)⟩ :=
            (congrArg τbar (hσbar_mk b)).trans
              (hτbar_mk ⟨b.S, b.isSpecOfField, (σl.app ⟨op b.S⟩).toFunctor.obj b.x⟩)
        _ = Quot.mk _ ⟨b.S, b.isSpecOfField, b.x⟩ := by
            refine Quot.sound ⟨b.S, b.isSpecOfField, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
            exact (Cat.Hom.toNatIso (ζ.W.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _ ≪≫
              (η.app b.x) ≪≫
              ((Cat.Hom.toNatIso (ζ.W.toStack.toSchPseudofunctor.mapId
                (.mk (op b.S)))).app _).symm
  have hirr : @IrreducibleSpace (dmFiniteTypeProperStacks.points wW.toStack) _ := by
    letI := ζ.irreducible
    exact Function.Surjective.irreducibleSpace hσbar_cont (fun q => ⟨τbar q, hστpt q⟩)
  have hσbase : σl ≫ ((wW.inclusionOver (Z.toStackOver Y)).left ≫
        (Z.inclusionOver Y).left ≫ (Y).toBase) =
      (ζ.W.inclusionOver Y).left ≫ (Y).toBase := by
    rw [← Category.assoc,
      show σl ≫ (wW.inclusionOver (Z.toStackOver Y)).left = φ from hs1,
      ← Category.assoc,
      show φ ≫ (Z.inclusionOver Y).left =
        (ζ.W.inclusionOver Y).left from hφ2]
  have hτbase : τl ≫ ((ζ.W.inclusionOver Y).left ≫ (Y).toBase) =
      (wW.inclusionOver (Z.toStackOver Y)).left ≫
        (Z.inclusionOver Y).left ≫ (Y).toBase := by
    rw [← Category.assoc,
      show τl ≫ (ζ.W.inclusionOver Y).left =
        (wW.inclusionOver (Z.toStackOver Y)).left ≫
          (Z.inclusionOver Y).left from hτ,
      Category.assoc]
  refine ⟨⟨hZ.2.1, hZ.2.2, hZ.1, wW, hirr, ?_, ?_, ζ.dimension, ?_⟩,
    Over.homMk σl hσbase, Over.homMk τl hτbase, φ,
    rfl, hσEquiv, hτEquiv, hs1, hφ2, hτ, rfl⟩
  · obtain ⟨U, p, hpE, hpS⟩ := ζ.etaleAtlas_exists
    exact ⟨U, p.vcomp σl,
      compositionRepresentableEtale p σl hpE hσE,
      compositionRepresentableSurjective p σl hpE hpS hσS⟩
  · intro U p hpE hpS
    exact ζ.etaleAtlases_reduced U (p.vcomp τl)
      (compositionRepresentableEtale p τl hpE hτE)
      (compositionRepresentableSurjective p τl hpE hpS hτS)
  · intro U p hpE hpS
    exact ζ.dimension_eq_atlas U (p.vcomp τl)
      (compositionRepresentableEtale p τl hpE hτE)
      (compositionRepresentableSurjective p τl hpE hpS hτS)
