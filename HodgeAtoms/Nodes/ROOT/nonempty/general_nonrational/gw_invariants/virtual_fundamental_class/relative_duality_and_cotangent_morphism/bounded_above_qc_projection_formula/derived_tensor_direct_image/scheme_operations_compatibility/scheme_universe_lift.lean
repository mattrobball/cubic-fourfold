module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
public import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLiftSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import TauCeti.Algebra.Category.Ring.ULift
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableEquivalence
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.ULift
import Oka.Geometry.RingedSpace.OpenImmersion
public import Mathlib.AlgebraicGeometry.AffineScheme
public import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedLimit.OlssonLaszloSituation
import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLiftCohomology
public import StacksFrontier.AlgebraicGeometry.AffineCohomologyVanishing.AffineBase
import Mathlib.Topology.Category.TopCat.EpiMono
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceOfUniv
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteEquivalenceTransport
import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionToAlgebraicSpaceTensor
import StacksFrontier.AlgebraicGeometry.Modules.PullbackAnyUniverse

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The functor from opens of the universe lift of a space to opens of the space,
given by direct image along the lift equivalence. -/
def uliftOpensFunctor (α : Type u) [TopologicalSpace α] :
    Opens (ULift.{u + 1} α) ⥤ Opens α where
  obj U := ⟨ULift.down '' U.carrier, (Homeomorph.ulift.isOpen_image).mpr U.isOpen⟩
  map {U V} f := homOfLE (by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, leOfHom f hy, rfl⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- The inverse functor, given by direct image along the inverse lift equivalence. -/
def uliftOpensInvFunctor (α : Type u) [TopologicalSpace α] :
    Opens α ⥤ Opens (ULift.{u + 1} α) where
  obj U := ⟨ULift.up '' U.carrier, (Homeomorph.ulift.symm.isOpen_image).mpr U.isOpen⟩
  map {U V} f := homOfLE (by
    rintro x ⟨y, hy, rfl⟩
    exact ⟨y, leOfHom f hy, rfl⟩)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

/-- Opens of a universe-lifted space are equivalent to opens of the space. -/
def uliftOpensEquiv (α : Type u) [TopologicalSpace α] :
    Opens (ULift.{u + 1} α) ≌ Opens α where
  functor := uliftOpensFunctor α
  inverse := uliftOpensInvFunctor α
  unitIso := NatIso.ofComponents (fun U => eqToIso (by
    apply Opens.ext
    ext ⟨x⟩
    show (⟨x⟩ : ULift.{u + 1} α) ∈ U.carrier ↔
      (⟨x⟩ : ULift.{u + 1} α) ∈ ULift.up '' (ULift.down '' U.carrier)
    constructor
    · intro hx
      exact ⟨x, ⟨(⟨x⟩ : ULift.{u + 1} α), hx, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨z, hz, rfl⟩, h⟩
      rw [ULift.up_down] at h
      subst h
      exact hz)) (fun {X Y} f => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun U => eqToIso (by
    apply Opens.ext
    ext x
    show x ∈ ULift.down '' (ULift.up '' U.carrier) ↔ x ∈ U.carrier
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, h⟩
      rw [ULift.down_up] at h
      subst h
      exact hz
    · intro hx
      exact ⟨ULift.up x, ⟨x, hx, rfl⟩, rfl⟩)) (fun {X Y} f => Subsingleton.elim _ _)

private lemma uliftOpensFunctor_isCoverPreserving (α : Type u) [TopologicalSpace α] :
    CoverPreserving (Opens.grothendieckTopology (ULift.{u + 1} α))
      (Opens.grothendieckTopology α) (uliftOpensFunctor α) := by
  refine ⟨fun {U S} hS => ?_⟩
  rw [Opens.mem_grothendieckTopology] at hS ⊢
  intro x hx
  obtain ⟨y, hyU, rfl⟩ := hx
  obtain ⟨V, f, hfS, hyV⟩ := hS y hyU
  exact ⟨(uliftOpensFunctor α).obj V, (uliftOpensFunctor α).map f,
    ⟨V, f, 𝟙 _, hfS, by simp⟩, ⟨y, hyV, rfl⟩⟩

private lemma uliftOpensFunctor_isContinuous (α : Type u) [TopologicalSpace α] :
    (uliftOpensFunctor α).IsContinuous (Opens.grothendieckTopology (ULift.{u + 1} α))
      (Opens.grothendieckTopology α) := by
  haveI : (uliftOpensFunctor α).IsEquivalence :=
    inferInstanceAs ((uliftOpensEquiv α).functor.IsEquivalence)
  haveI : RepresentablyFlat (uliftOpensFunctor α) := by infer_instance
  rw [Functor.isContinuous_iff_coverPreserving]
  exact uliftOpensFunctor_isCoverPreserving α

/-- The neighbourhoods of a lifted point are equivalent to those of the original
point, by direct image along `ULift.down`. -/
private abbrev uliftNhdsEquiv (Y : LocallyRingedSpace.{u}) (x₀ : ↥Y) :
    OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩ ≌ OpenNhds x₀ where
  functor :=
    { obj := fun U => ⟨⟨ULift.down.{u + 1} '' U.val.carrier,
        (Homeomorph.ulift.isOpen_image).mpr U.val.isOpen⟩, ⟨⟨x₀⟩, U.property, rfl⟩⟩
      map := fun {U V} i => homOfLE (by
        intro t ht
        obtain ⟨y, hy, rfl⟩ := ht
        exact ⟨y, leOfHom i hy, rfl⟩) }
  inverse :=
    { obj := fun U => ⟨⟨ULift.up.{u + 1} '' U.val.carrier,
        (Homeomorph.ulift.symm.isOpen_image).mpr U.val.isOpen⟩, ⟨x₀, U.property, rfl⟩⟩
      map := fun {U V} i => homOfLE (by
        intro t ht
        obtain ⟨y, hy, rfl⟩ := ht
        exact ⟨y, leOfHom i hy, rfl⟩) }
  unitIso := NatIso.ofComponents (fun U => eqToIso (by
    apply Subtype.ext
    apply Opens.ext
    ext ⟨y⟩
    show ⟨y⟩ ∈ U.val.carrier ↔ ⟨y⟩ ∈ ULift.up.{u + 1} '' (ULift.down.{u + 1} '' U.val.carrier)
    constructor
    · intro hy
      exact ⟨ULift.down.{u + 1} (⟨y⟩ : ULift.{u + 1} ↥Y), ⟨⟨y⟩, hy, rfl⟩, rfl⟩
    · rintro ⟨t, ⟨s, hs, rfl⟩, h⟩
      have hsy : s.down = y := congrArg ULift.down h
      subst hsy
      exact hs)) (fun {X Y} i => Subsingleton.elim _ _)
  counitIso := NatIso.ofComponents (fun U => eqToIso (by
    apply Subtype.ext
    apply Opens.ext
    ext y
    show y ∈ ULift.down.{u + 1} '' (ULift.up.{u + 1} '' U.val.carrier) ↔ y ∈ U.val.carrier
    constructor
    · rintro ⟨t, ⟨s, hs, rfl⟩, rfl⟩
      exact hs
    · intro hy
      exact ⟨ULift.up.{u + 1} y, ⟨y, hy, rfl⟩, rfl⟩)) (fun {X Y} i => Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The stalk of the lifted structure presheaf at a lifted point is the lift of the
stalk at the original point. -/
private noncomputable def stalkULiftIso (Y : LocallyRingedSpace.{u})
    (p : ULift.{u + 1} ↥Y) :
    @TopCat.Presheaf.stalk _ _ _ (TopCat.of (ULift.{u + 1} ↥Y)) ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙
        HodgeAtoms.commRingUniverseLift.{u + 1, u}) p ≅
      HodgeAtoms.commRingUniverseLift.{u + 1, u}.obj (Y.presheaf.stalk p.down) := by
  obtain ⟨x₀⟩ := p
  let ψ := (uliftNhdsEquiv Y x₀).functor
  let D₀ : (OpenNhds x₀)ᵒᵖ ⥤ CommRingCat.{u} :=
    (OpenNhds.inclusion x₀).op ⋙ Y.presheaf
  let L := HodgeAtoms.commRingUniverseLift.{u + 1, u}
  have hpres : CategoryTheory.Limits.PreservesColimit D₀ L := by
    have hfun : HodgeAtoms.commRingUniverseLift.{u + 1, u} =
        CommRingCat.uliftFunctor.{u + 1, u} :=
      rfl
    show CategoryTheory.Limits.PreservesColimit D₀
      HodgeAtoms.commRingUniverseLift.{u + 1, u}
    rw [hfun]
    infer_instance
  haveI := hpres
  let pIso : L.obj (CategoryTheory.Limits.colimit D₀) ≅
      CategoryTheory.Limits.colimit (D₀ ⋙ L) :=
    (CategoryTheory.Limits.isColimitOfPreserves L
      (CategoryTheory.Limits.colimit.isColimit D₀)).coconePointUniqueUpToIso
        (CategoryTheory.Limits.colimit.isColimit _)
  have hψθ : ∀ U : OpenNhds x₀,
      ψ.obj ((uliftNhdsEquiv Y x₀).inverse.obj U) = U := fun U => by
    apply Subtype.ext
    apply Opens.ext
    ext y
    show y ∈ ULift.down '' (ULift.up '' U.val.carrier) ↔ y ∈ U.val.carrier
    constructor
    · rintro ⟨t, ⟨s, hs, rfl⟩, rfl⟩
      exact hs
    · intro hy
      exact ⟨ULift.up y, ⟨y, hy, rfl⟩, rfl⟩
  have hθψ : ∀ U : OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩,
      (uliftNhdsEquiv Y x₀).inverse.obj (ψ.obj U) = U := fun U => by
    apply Subtype.ext
    apply Opens.ext
    ext ⟨y⟩
    show (⟨y⟩ : ULift.{u + 1} ↥Y) ∈ ULift.up.{u + 1} '' (ULift.down.{u + 1} '' U.val.carrier) ↔
      (⟨y⟩ : ULift.{u + 1} ↥Y) ∈ U.val.carrier
    constructor
    · rintro ⟨t, ⟨s, hs, rfl⟩, h⟩
      have hsy : s.down = y := congrArg ULift.down h
      subst hsy
      exact hs
    · intro hy
      exact ⟨ULift.down.{u + 1} (⟨y⟩ : ULift.{u + 1} ↥Y), ⟨⟨y⟩, hy, rfl⟩, rfl⟩
  let eop : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ ≌ (OpenNhds x₀)ᵒᵖ :=
    { functor := ψ.op
      inverse := (uliftNhdsEquiv Y x₀).inverse.op
      unitIso := NatIso.ofComponents (fun U => eqToIso (congrArg Opposite.op (hθψ U.unop)).symm)
        (fun {X' Y'} i => Subsingleton.elim _ _)
      counitIso := NatIso.ofComponents (fun U => eqToIso (congrArg Opposite.op (hψθ U.unop)))
        (fun {X' Y'} i => Subsingleton.elim _ _) }
  let wIso : CategoryTheory.Limits.colimit (D₀ ⋙ L) ≅
      CategoryTheory.Limits.colimit ((OpenNhds.inclusion (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩).op ⋙
        (uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ L) :=
    ((CategoryTheory.Limits.colimit.isColimit _).coconePointUniqueUpToIso
      ((CategoryTheory.Limits.colimit.isColimit (D₀ ⋙ L)).whiskerEquivalence eop)).symm
  have hp1 : ∀ j : (OpenNhds x₀)ᵒᵖ,
      L.map (CategoryTheory.Limits.colimit.ι D₀ j) ≫ pIso.hom =
        CategoryTheory.Limits.colimit.ι (D₀ ⋙ L) j :=
    fun j => CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_hom
      (CategoryTheory.Limits.isColimitOfPreserves L (CategoryTheory.Limits.colimit.isColimit D₀))
      (CategoryTheory.Limits.colimit.isColimit _) j
  have hpinv : ∀ j : (OpenNhds x₀)ᵒᵖ,
      CategoryTheory.Limits.colimit.ι (D₀ ⋙ L) j ≫ pIso.inv =
        L.map (CategoryTheory.Limits.colimit.ι D₀ j) :=
    fun j => CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_inv
      (CategoryTheory.Limits.isColimitOfPreserves L (CategoryTheory.Limits.colimit.isColimit D₀))
      (CategoryTheory.Limits.colimit.isColimit _) j
  have hleg : ∀ U : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ,
      CategoryTheory.Limits.colimit.ι (D₀ ⋙ L) (ψ.op.obj U) ≫ wIso.hom =
        CategoryTheory.Limits.colimit.ι (ψ.op ⋙ D₀ ⋙ L) U :=
    fun U => CategoryTheory.Limits.IsColimit.comp_coconePointUniqueUpToIso_inv
        (CategoryTheory.Limits.colimit.isColimit _)
        ((CategoryTheory.Limits.colimit.isColimit (D₀ ⋙ L)).whiskerEquivalence eop) U
  refine ⟨CategoryTheory.Limits.colimit.desc _ ⟨L.obj (CategoryTheory.Limits.colimit D₀),
    { app := fun (U : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ) => L.map (CategoryTheory.Limits.colimit.ι D₀ (ψ.op.obj U))
      naturality := fun {U V} i => by
        simp only [CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp]
        exact congrArg L.map (CategoryTheory.Limits.colimit.w D₀ (ψ.op.map i)) }⟩,
    pIso.hom ≫ wIso.hom, ?_, ?_⟩
  · apply CategoryTheory.Limits.colimit.hom_ext
    intro U
    simp only [← CategoryTheory.Category.assoc]
    rw [CategoryTheory.Limits.colimit.ι_desc, hp1, hleg]
    exact (CategoryTheory.Category.comp_id _).symm
  · have hw : wIso.hom ≫
          CategoryTheory.Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩).op ⋙ ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ L)) ⟨L.obj (CategoryTheory.Limits.colimit D₀),
              { app := fun (U : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ) => L.map (CategoryTheory.Limits.colimit.ι D₀ (ψ.op.obj U))
                naturality := fun {U V} i => by
                  simp only [CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp]
                  exact congrArg L.map (CategoryTheory.Limits.colimit.w D₀ (ψ.op.map i)) }⟩ =
          pIso.inv := by
      apply CategoryTheory.Limits.colimit.hom_ext
      intro j
      have hj : ψ.op.obj ((uliftNhdsEquiv Y x₀).inverse.op.obj j) = j :=
        congrArg Opposite.op (hψθ j.unop)
      have hιj : CategoryTheory.Limits.colimit.ι (D₀ ⋙ L) j =
          (D₀ ⋙ L).map (eqToHom hj.symm) ≫
            CategoryTheory.Limits.colimit.ι (D₀ ⋙ L)
              (ψ.op.obj ((uliftNhdsEquiv Y x₀).inverse.op.obj j)) :=
        (CategoryTheory.Limits.colimit.w (D₀ ⋙ L) (eqToHom hj.symm)).symm
      have e1 : CategoryTheory.Limits.colimit.ι (D₀ ⋙ L) j ≫ wIso.hom =
          (D₀ ⋙ L).map (eqToHom hj.symm) ≫
            CategoryTheory.Limits.colimit.ι (ψ.op ⋙ D₀ ⋙ L)
              ((uliftNhdsEquiv Y x₀).inverse.op.obj j) := by
        rw [hιj, CategoryTheory.Category.assoc ((D₀ ⋙ L).map (eqToHom hj.symm))
          (CategoryTheory.Limits.colimit.ι (D₀ ⋙ L)
            (ψ.op.obj ((uliftNhdsEquiv Y x₀).inverse.op.obj j))) wIso.hom, hleg] <;> rfl
      calc CategoryTheory.Limits.colimit.ι (D₀ ⋙ L) j ≫ (wIso.hom ≫
            CategoryTheory.Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩).op ⋙ ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ L)) ⟨L.obj (CategoryTheory.Limits.colimit D₀),
              { app := fun (U : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ) => L.map (CategoryTheory.Limits.colimit.ι D₀ (ψ.op.obj U))
                naturality := fun {U V} i => by
                  simp only [CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp]
                  exact congrArg L.map (CategoryTheory.Limits.colimit.w D₀ (ψ.op.map i)) }⟩) =
          (D₀ ⋙ L).map (eqToHom hj.symm) ≫
            (CategoryTheory.Limits.colimit.ι (ψ.op ⋙ D₀ ⋙ L)
                ((uliftNhdsEquiv Y x₀).inverse.op.obj j) ≫
              CategoryTheory.Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩).op ⋙ ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ L)) ⟨L.obj (CategoryTheory.Limits.colimit D₀),
                { app := fun (U : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ) => L.map (CategoryTheory.Limits.colimit.ι D₀ (ψ.op.obj U))
                  naturality := fun {U V} i => by
                    simp only [CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp]
                    exact congrArg L.map (CategoryTheory.Limits.colimit.w D₀ (ψ.op.map i)) }⟩) := by
            rw [← CategoryTheory.Category.assoc, e1, CategoryTheory.Category.assoc]
        _ = (D₀ ⋙ L).map (eqToHom hj.symm) ≫
              L.map (CategoryTheory.Limits.colimit.ι D₀
                (ψ.op.obj ((uliftNhdsEquiv Y x₀).inverse.op.obj j))) := by
            congr 1
            exact CategoryTheory.Limits.colimit.ι_desc _ _
        _ = CategoryTheory.Limits.colimit.ι (D₀ ⋙ L) j ≫ pIso.inv := by
            rw [hιj, CategoryTheory.Category.assoc ((D₀ ⋙ L).map (eqToHom hj.symm))
              (CategoryTheory.Limits.colimit.ι (D₀ ⋙ L)
                (ψ.op.obj ((uliftNhdsEquiv Y x₀).inverse.op.obj j))) pIso.inv, hpinv]
    calc (pIso.hom ≫ wIso.hom) ≫
          CategoryTheory.Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩).op ⋙ ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ L)) ⟨L.obj (CategoryTheory.Limits.colimit D₀),
            { app := fun (U : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ) => L.map (CategoryTheory.Limits.colimit.ι D₀ (ψ.op.obj U))
              naturality := fun {U V} i => by
                simp only [CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp]
                exact congrArg L.map (CategoryTheory.Limits.colimit.w D₀ (ψ.op.map i)) }⟩ =
        pIso.hom ≫ (wIso.hom ≫
          CategoryTheory.Limits.colimit.desc ((OpenNhds.inclusion (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩).op ⋙ ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ L)) ⟨L.obj (CategoryTheory.Limits.colimit D₀),
            { app := fun (U : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ) => L.map (CategoryTheory.Limits.colimit.ι D₀ (ψ.op.obj U))
              naturality := fun {U V} i => by
                simp only [CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp]
                exact congrArg L.map (CategoryTheory.Limits.colimit.w D₀ (ψ.op.map i)) }⟩) :=
          CategoryTheory.Category.assoc _ _ _
      _ = pIso.hom ≫ pIso.inv := by rw [hw]
      _ = 𝟙 _ := CategoryTheory.Iso.hom_inv_id pIso


/-- The stalks of the lifted structure presheaf are local rings: the stalk at a
lifted point is the universe lift of the stalk at the original point. -/
private lemma locallyRingedSpaceULift_isLocalRing (Y : LocallyRingedSpace.{u}) :
    ∀ x : ↥(TopCat.of (ULift.{u + 1} ↥Y)),
      IsLocalRing (@TopCat.Presheaf.stalk CommRingCat.{u + 1} _ _
        (TopCat.of (ULift.{u + 1} ↥Y))
        ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙
          HodgeAtoms.commRingUniverseLift.{u + 1, u}) x) := by
  intro x
  obtain ⟨x₀⟩ := x
  haveI : IsLocalRing ↥(Y.presheaf.stalk x₀) := Y.isLocalRing x₀
  haveI : Nontrivial
      ↥(HodgeAtoms.commRingUniverseLift.{u + 1, u}.obj (Y.presheaf.stalk x₀)) :=
    inferInstanceAs (Nontrivial (ULift.{u + 1} ↥(Y.presheaf.stalk x₀)))
  haveI : IsLocalRing
      ↥(HodgeAtoms.commRingUniverseLift.{u + 1, u}.obj (Y.presheaf.stalk x₀)) :=
    IsLocalRing.of_surjective'
      (ULift.ringEquiv (R := ↥(Y.presheaf.stalk x₀))).symm.toRingHom (fun z => ⟨z.down, rfl⟩)
  haveI : Nontrivial
      ↥(@TopCat.Presheaf.stalk CommRingCat.{u + 1} _ _
        (TopCat.of (ULift.{u + 1} ↥Y)) ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙
          HodgeAtoms.commRingUniverseLift.{u + 1, u}) ⟨x₀⟩) :=
    ⟨⟨(stalkULiftIso Y ⟨x₀⟩).commRingCatIsoToRingEquiv.symm.toRingHom 0,
      (stalkULiftIso Y ⟨x₀⟩).commRingCatIsoToRingEquiv.symm.toRingHom 1, fun h =>
        zero_ne_one (congrArg ULift.down
          ((stalkULiftIso Y ⟨x₀⟩).commRingCatIsoToRingEquiv.symm.injective h))⟩⟩
  exact IsLocalRing.of_surjective'
    (stalkULiftIso Y ⟨x₀⟩).commRingCatIsoToRingEquiv.symm.toRingHom
    (fun z => ⟨(stalkULiftIso Y ⟨x₀⟩).commRingCatIsoToRingEquiv z,
      (stalkULiftIso Y ⟨x₀⟩).commRingCatIsoToRingEquiv.symm.apply_symm_apply z⟩)

/-- The universe lift of a locally ringed space: carrier lifted, sections lifted. -/
def locallyRingedSpaceULift (Y : LocallyRingedSpace.{u}) : LocallyRingedSpace.{u + 1} where
  carrier := TopCat.of (ULift.{u + 1} ↥Y)
  presheaf := (uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙
    HodgeAtoms.commRingUniverseLift.{u + 1, u}
  IsSheaf := by
    show Presheaf.IsSheaf (Opens.grothendieckTopology (ULift.{u + 1} ↥Y))
      ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ HodgeAtoms.commRingUniverseLift.{u + 1, u})
    haveI := uliftOpensFunctor_isContinuous ↥Y
    have : ReflectsLimitsOfSize.{u + 1, u + 1} (forget CommRingCat.{u + 1}) :=
      reflectsLimits_of_reflectsIsomorphisms
    apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget CommRingCat.{u + 1})
    rw [isSheaf_iff_isSheaf_of_type]
    change Presieve.IsSheaf _ (((uliftOpensFunctor ↥Y).op ⋙ (Y.presheaf ⋙
      forget CommRingCat.{u})) ⋙ uliftFunctor.{u + 1, u})
    apply Presieve.isSheaf_comp_uliftFunctor
    rw [← isSheaf_iff_isSheaf_of_type]
    have hY : Presheaf.IsSheaf (Opens.grothendieckTopology ↥Y)
        (Y.presheaf ⋙ forget CommRingCat.{u}) :=
      Presheaf.isSheaf_comp_of_isSheaf _ _ (forget CommRingCat.{u}) Y.IsSheaf
    exact Functor.op_comp_isSheaf_of_isSheaf (uliftOpensFunctor ↥Y) _ _ _ hY
  isLocalRing := locallyRingedSpaceULift_isLocalRing Y

set_option backward.isDefEq.respectTransparency false in
/-- The germ characterization of `stalkULiftIso`: it sends the germ of a lifted
section to the lift of the germ of the original section. -/
private lemma stalkULiftIso_germ (Y : LocallyRingedSpace.{u}) (p : ULift.{u + 1} ↥Y)
    (U : Opens (ULift.{u + 1} ↥Y)) (hx : p ∈ U) :
    (locallyRingedSpaceULift Y).presheaf.germ U p hx ≫ (stalkULiftIso Y p).hom =
      HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
        (Y.presheaf.germ ((uliftOpensFunctor ↥Y).obj U) p.down ⟨p, hx, rfl⟩) := by
  obtain ⟨x₀⟩ := p
  show (locallyRingedSpaceULift Y).presheaf.germ U ⟨x₀⟩ hx ≫
      CategoryTheory.Limits.colimit.desc
        ((OpenNhds.inclusion (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩).op ⋙
          ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ HodgeAtoms.commRingUniverseLift.{u + 1, u}))
        ⟨HodgeAtoms.commRingUniverseLift.{u + 1, u}.obj (Y.presheaf.stalk x₀),
          { app := fun (V : (OpenNhds (X := TopCat.of (ULift.{u + 1} ↥Y)) ⟨x₀⟩)ᵒᵖ) =>
            HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
              (CategoryTheory.Limits.colimit.ι ((OpenNhds.inclusion x₀).op ⋙ Y.presheaf)
                (((uliftNhdsEquiv Y x₀).functor).op.obj V))
            naturality := fun {V W} i => by
              simp only [CategoryTheory.Functor.comp_map, ← CategoryTheory.Functor.map_comp]
              exact congrArg HodgeAtoms.commRingUniverseLift.map
                (CategoryTheory.Limits.colimit.w ((OpenNhds.inclusion x₀).op ⋙ Y.presheaf)
                  (((uliftNhdsEquiv Y x₀).functor).op.map i)) }⟩ = _
  exact CategoryTheory.Limits.colimit.ι_desc _ _

/-- The underlying continuous map of the lifted morphism. -/
private def locallyRingedSpaceULiftMapBase {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    TopCat.of (ULift.{u + 1} ↥Y) ⟶ TopCat.of (ULift.{u + 1} ↥Z) :=
  TopCat.ofHom ⟨ULift.map ⇑f.toHom.base, (Homeomorph.ulift.symm.continuous).comp
    (f.toHom.base.hom.continuous.comp Homeomorph.ulift.continuous)⟩

/-- The underlying continuous map of the lifted morphism, typed over the lifted spaces. -/
private def locallyRingedSpaceULiftMapBaseCast {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    (locallyRingedSpaceULift Y).toTopCat ⟶ (locallyRingedSpaceULift Z).toTopCat :=
  eqToHom rfl ≫ locallyRingedSpaceULiftMapBase f ≫ eqToHom rfl

/-- Compatibility of inverse images with the opens functors of a lifted morphism. -/
private def locallyRingedSpaceULiftMapOpensIso {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    (uliftOpensFunctor ↥Z).op ⋙ (Opens.map f.toHom.base).op ≅
      (Opens.map (locallyRingedSpaceULiftMapBase f)).op ⋙ (uliftOpensFunctor ↥Y).op :=
  NatIso.ofComponents (fun U => eqToIso (by
    apply congrArg Opposite.op
    apply Opens.ext
    ext x
    show x ∈ f.toHom.base ⁻¹' (ULift.down '' U.unop.carrier) ↔
      x ∈ ULift.down '' ((locallyRingedSpaceULiftMapBase f) ⁻¹' U.unop.carrier)
    constructor
    · intro hx
      obtain ⟨y, hyU, hyd⟩ := hx
      refine ⟨ULift.up x, ?_, rfl⟩
      show ULift.up (f.toHom.base x) ∈ U.unop.carrier
      have hup : ULift.up (f.toHom.base x) = y :=
        (congrArg ULift.up hyd.symm).trans (ULift.up_down y)
      exact hup.symm ▸ hyU
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ULift.map ⇑f.toHom.base y, hy, rfl⟩)) (fun {X Y'} i => Subsingleton.elim _ _)

/-- The structure-sheaf map of the lifted morphism. -/
private noncomputable def locallyRingedSpaceULiftMapC {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    (locallyRingedSpaceULift Z).presheaf ⟶
      (locallyRingedSpaceULiftMapBaseCast f) _* (locallyRingedSpaceULift Y).presheaf := by
  show ((uliftOpensFunctor ↥Z).op ⋙ Z.presheaf ⋙ HodgeAtoms.commRingUniverseLift.{u + 1, u}) ⟶
    (Opens.map (locallyRingedSpaceULiftMapBaseCast f)).op ⋙
      ((uliftOpensFunctor ↥Y).op ⋙ Y.presheaf ⋙ HodgeAtoms.commRingUniverseLift.{u + 1, u})
  exact Functor.whiskerRight (Functor.whiskerLeft _ f.toHom.c)
      HodgeAtoms.commRingUniverseLift.{u + 1, u} ≫
    Functor.whiskerRight
      (Functor.whiskerRight (locallyRingedSpaceULiftMapOpensIso f).hom Y.presheaf)
      HodgeAtoms.commRingUniverseLift.{u + 1, u}

set_option backward.isDefEq.respectTransparency false in
/-- The lifted morphism induces local ring homomorphisms on stalks. -/
private lemma locallyRingedSpaceULiftMap_prop {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    ∀ x : ↥(TopCat.of (ULift.{u + 1} ↥Y)),
      IsLocalHom ((((PresheafedSpace.Hom.mk (locallyRingedSpaceULiftMapBaseCast f)
        (locallyRingedSpaceULiftMapC f) :
        (locallyRingedSpaceULift Y).toPresheafedSpace ⟶
          (locallyRingedSpaceULift Z).toPresheafedSpace).stalkMap x).hom)) := by
  intro x
  obtain ⟨x₀⟩ := x
  set α : (locallyRingedSpaceULift Y).toPresheafedSpace ⟶
      (locallyRingedSpaceULift Z).toPresheafedSpace :=
    PresheafedSpace.Hom.mk (locallyRingedSpaceULiftMapBaseCast f)
      (locallyRingedSpaceULiftMapC f) with hα
  have hbase : ∀ s : ↥Y, α.base ⟨s⟩ = ⟨f.toHom.base s⟩ := fun s => rfl
  have hx : α.base ⟨x₀⟩ = ⟨f.toHom.base x₀⟩ := hbase x₀
  have hc : ∀ U : Opens (ULift.{u + 1} ↥Z), α.c.app (Opposite.op U) =
      HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
        (f.toHom.c.app (Opposite.op ((uliftOpensFunctor ↥Z).obj U)) ≫
          Y.presheaf.map ((locallyRingedSpaceULiftMapOpensIso f).hom.app (Opposite.op U))) := by
    intro U
    have happ : α.c.app (Opposite.op U) =
        HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
          (f.toHom.c.app (Opposite.op ((uliftOpensFunctor ↥Z).obj U))) ≫
          HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
            (Y.presheaf.map ((locallyRingedSpaceULiftMapOpensIso f).hom.app (Opposite.op U))) :=
      rfl
    rw [happ, ← CategoryTheory.Functor.map_comp]
  have hsq : α.stalkMap ⟨x₀⟩ ≫ (stalkULiftIso Y ⟨x₀⟩).hom =
      (stalkULiftIso Z (α.base ⟨x₀⟩)).hom ≫
        HodgeAtoms.commRingUniverseLift.{u + 1, u}.map (f.toHom.stalkMap x₀) := by
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hxU
    rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc,
      PresheafedSpace.stalkMap_germ, CategoryTheory.Category.assoc,
      stalkULiftIso_germ, hc, ← CategoryTheory.Functor.map_comp,
      stalkULiftIso_germ,
      ← CategoryTheory.Functor.map_comp _
        (Z.presheaf.germ ((uliftOpensFunctor ↥Z).obj U) (α.base ⟨x₀⟩).down
          ⟨α.base ⟨x₀⟩, hxU, rfl⟩) (f.toHom.stalkMap x₀)]
    show _ = HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
      (Z.presheaf.germ ((uliftOpensFunctor ↥Z).obj U) (f.toHom.base x₀)
        ⟨α.base ⟨x₀⟩, hxU, rfl⟩ ≫ f.toHom.stalkMap x₀)
    rw [PresheafedSpace.stalkMap_germ]
    simp only [CategoryTheory.Category.assoc]
    show HodgeAtoms.commRingUniverseLift.{u + 1, u}.map
        (f.toHom.c.app (Opposite.op ((uliftOpensFunctor ↥Z).obj U)) ≫
          Y.presheaf.map ((locallyRingedSpaceULiftMapOpensIso f).hom.app (Opposite.op U)) ≫
            Y.presheaf.germ ((uliftOpensFunctor ↥Y).obj
              ((Opens.map (locallyRingedSpaceULiftMapBase f)).obj U)) x₀
              ⟨⟨x₀⟩, hxU, rfl⟩) = _
    congr 1
    congr 1
    exact TopCat.Presheaf.germ_res' _ _ _ _
  have hmap : α.stalkMap ⟨x₀⟩ = (stalkULiftIso Z (α.base ⟨x₀⟩)).hom ≫
      HodgeAtoms.commRingUniverseLift.{u + 1, u}.map (f.toHom.stalkMap x₀) ≫
        (stalkULiftIso Y ⟨x₀⟩).inv := by
    calc α.stalkMap ⟨x₀⟩ = α.stalkMap ⟨x₀⟩ ≫ (stalkULiftIso Y ⟨x₀⟩).hom ≫
          (stalkULiftIso Y ⟨x₀⟩).inv := by
          rw [CategoryTheory.Iso.hom_inv_id, CategoryTheory.Category.comp_id]
      _ = (stalkULiftIso Z (α.base ⟨x₀⟩)).hom ≫
          HodgeAtoms.commRingUniverseLift.{u + 1, u}.map (f.toHom.stalkMap x₀) ≫
            (stalkULiftIso Y ⟨x₀⟩).inv := by
          rw [← CategoryTheory.Category.assoc, hsq, CategoryTheory.Category.assoc]
  have hlift : IsLocalHom
      (HodgeAtoms.commRingUniverseLift.{u + 1, u}.map (f.toHom.stalkMap x₀)).hom := by
    show IsLocalHom ((ULift.ringEquiv (R := ↥(Y.presheaf.stalk x₀))).symm.toRingHom.comp
      ((f.toHom.stalkMap x₀).hom.comp
        (ULift.ringEquiv (R := ↥(Z.presheaf.stalk (f.toHom.base x₀)))).toRingHom))
    haveI : IsLocalHom (f.toHom.stalkMap x₀).hom := f.prop x₀
    haveI : IsLocalHom
        ((ULift.ringEquiv (R := ↥(Y.presheaf.stalk x₀))) :
          ULift.{u + 1} ↥(Y.presheaf.stalk x₀) ≃+* ↥(Y.presheaf.stalk x₀)).symm.toRingHom :=
      ⟨fun a ha => ha.map (ULift.ringEquiv (R := ↥(Y.presheaf.stalk x₀))).toRingHom⟩
    haveI : IsLocalHom
        ((ULift.ringEquiv (R := ↥(Z.presheaf.stalk (f.toHom.base x₀))) :
          ULift.{u + 1} ↥(Z.presheaf.stalk (f.toHom.base x₀)) ≃+*
            ↥(Z.presheaf.stalk (f.toHom.base x₀)))).toRingHom :=
      ⟨fun a ha => ha.map
          (ULift.ringEquiv (R := ↥(Z.presheaf.stalk (f.toHom.base x₀)))).symm.toRingHom⟩
    infer_instance
  haveI : IsLocalHom (stalkULiftIso Z (α.base ⟨x₀⟩)).hom.hom :=
    ⟨fun a ha => by simpa using ha.map (stalkULiftIso Z (α.base ⟨x₀⟩)).inv.hom⟩
  haveI : IsLocalHom (stalkULiftIso Y ⟨x₀⟩).inv.hom :=
    ⟨fun a ha => by simpa using ha.map (stalkULiftIso Y ⟨x₀⟩).hom.hom⟩
  haveI := hlift
  rw [hmap]
  show IsLocalHom (((stalkULiftIso Y ⟨x₀⟩).inv.hom).comp
    ((HodgeAtoms.commRingUniverseLift.{u + 1, u}.map (f.toHom.stalkMap x₀)).hom.comp
      (stalkULiftIso Z (α.base ⟨x₀⟩)).hom.hom))
  infer_instance

/-- The universe lift of a morphism of locally ringed spaces. -/
noncomputable def locallyRingedSpaceULiftMap {Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ Z) :
    locallyRingedSpaceULift Y ⟶ locallyRingedSpaceULift Z where
  base := locallyRingedSpaceULiftMapBaseCast f
  c := locallyRingedSpaceULiftMapC f
  prop := locallyRingedSpaceULiftMap_prop f

/-- The ring map from a lifted ring to the global sections of the universe lift
of its spectrum, given by global sections of the original spectrum. -/
private noncomputable def uliftSpecRingHom (R : CommRingCat.{u}) :
    CommRingCat.uliftFunctor.{u + 1}.obj R ⟶
      LocallyRingedSpace.Γ.obj (Opposite.op (Spec.locallyRingedSpaceObj R).ulift.{u + 1}) :=
  CommRingCat.uliftFunctor.{u + 1}.map (toSpecΓ R) ≫
    (LocallyRingedSpace.uliftΓIso.{u + 1} (Spec.locallyRingedSpaceObj R)).inv

/-- The canonical map from the universe lift of a spectrum to the spectrum of
the lifted ring. -/
private noncomputable def uliftSpecMap (R : CommRingCat.{u}) :
    (Spec.locallyRingedSpaceObj R).ulift.{u + 1} ⟶
      Spec.locallyRingedSpaceObj (CommRingCat.uliftFunctor.{u + 1}.obj R) :=
  (Spec.locallyRingedSpaceObj R).ulift.{u + 1}.toΓSpec ≫
    Spec.locallyRingedSpaceMap (uliftSpecRingHom R)

/-- The map on global sections of the canonical map to a lifted spectrum is the
defining ring map, after pullback of a global section from a ring element. -/
private lemma uliftSpecMap_Γ_map_apply (R : CommRingCat.{u})
    (a : CommRingCat.uliftFunctor.{u + 1}.obj R) :
    (LocallyRingedSpace.Γ.map (uliftSpecMap R).op).hom ((toSpecΓ _).hom a) =
      (uliftSpecRingHom R).hom a := by
  have h : (ΓSpec.locallyRingedSpaceAdjunction.homEquiv _ _).symm (uliftSpecMap R) =
      Opposite.op (uliftSpecRingHom R) :=
    (ΓSpec.locallyRingedSpaceAdjunction.homEquiv _ _).symm_apply_eq.mpr (by
      rw [ΓSpec.locallyRingedSpaceAdjunction_homEquiv_apply]; rfl)
  have h3 : uliftSpecRingHom R =
      toSpecΓ (CommRingCat.uliftFunctor.{u + 1}.obj R) ≫
        LocallyRingedSpace.Γ.map (uliftSpecMap R).op :=
    calc uliftSpecRingHom R =
        (Opposite.op (uliftSpecRingHom R)).unop := (Quiver.Hom.unop_op _).symm
      _ = (LocallyRingedSpace.Γ.rightOp.map (uliftSpecMap R) ≫
          ΓSpec.locallyRingedSpaceAdjunction.counit.app _).unop :=
        congrArg Quiver.Hom.unop
          (h.symm.trans (ΓSpec.locallyRingedSpaceAdjunction.homEquiv_counit _ _
            (uliftSpecMap R)))
      _ = (ΓSpec.locallyRingedSpaceAdjunction.counit.app _).unop ≫
          (LocallyRingedSpace.Γ.rightOp.map (uliftSpecMap R)).unop := unop_comp
      _ = toSpecΓ (CommRingCat.uliftFunctor.{u + 1}.obj R) ≫
          LocallyRingedSpace.Γ.map (uliftSpecMap R).op := by
        have stepA : (ΓSpec.locallyRingedSpaceAdjunction.counit.app
            (Opposite.op (CommRingCat.uliftFunctor.{u + 1}.obj R))).unop =
            toSpecΓ (CommRingCat.uliftFunctor.{u + 1}.obj R) :=
          (congrArg Quiver.Hom.unop
            (ΓSpec.locallyRingedSpaceAdjunction_counit_app _)).trans
            (Quiver.Hom.unop_op _)
        have stepB : (LocallyRingedSpace.Γ.rightOp.map (uliftSpecMap R)).unop =
            LocallyRingedSpace.Γ.map (uliftSpecMap R).op :=
          (congrArg Quiver.Hom.unop (Functor.rightOp_map _ _)).trans
            (Quiver.Hom.unop_op _)
        rw [stepA, stepB]
        rfl
  have h4 : (uliftSpecRingHom R).hom a =
      (LocallyRingedSpace.Γ.map (uliftSpecMap R).op).hom ((toSpecΓ _).hom a) := by
    rw [h3]
    rfl
  exact h4.symm

/-- On points, the canonical map to a lifted spectrum contracts a prime ideal
along the lift equivalence of rings. -/
private lemma uliftSpecMap_base_apply (R : CommRingCat.{u}) (p : PrimeSpectrum R) :
    (uliftSpecMap R).base ⟨p⟩ =
      PrimeSpectrum.comap ULift.ringEquiv.toRingHom p := by
  have hcomap : PrimeSpectrum.comap (toSpecΓ R).hom
        ((Spec.locallyRingedSpaceObj R).toΓSpecFun p) = p := by
    refine PrimeSpectrum.ext (Ideal.ext fun x => ?_)
    dsimp
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff
      ((Spec.structureSheaf R).presheaf.stalk p) p.asIdeal x]
    rfl
  have hφ : ∀ a : CommRingCat.uliftFunctor.{u + 1}.obj R,
      (uliftSpecRingHom R).hom a = ULift.up ((toSpecΓ R).hom a.down) := by
    intro ⟨a0⟩
    exact (LocallyRingedSpace.uliftΓIso_inv_apply _ _).trans (by congr 1)
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro a
  have hbase : (uliftSpecMap R).base ⟨p⟩ =
      PrimeSpectrum.comap (uliftSpecRingHom R).hom
        ((Spec.locallyRingedSpaceObj R).ulift.toΓSpecFun ⟨p⟩) := rfl
  have step1 : (uliftSpecRingHom R).hom a ∈
        ((Spec.locallyRingedSpaceObj R).ulift.toΓSpecFun ⟨p⟩).asIdeal ↔
      ¬ IsUnit ((Spec.locallyRingedSpaceObj R).ulift.presheaf.Γgerm ⟨p⟩
        ((uliftSpecRingHom R).hom a)) :=
    not_not.symm.trans (not_iff_not.mpr
      (LocallyRingedSpace.notMem_prime_iff_unit_in_stalk
        ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}) _ ⟨p⟩))
  have hgerm := LocallyRingedSpace.uliftStalkRingEquiv_germ.{u + 1}
    (Spec.locallyRingedSpaceObj R) ⊤ p trivial (ULift.up ((toSpecΓ R).hom a.down))
  have hgerm2 : (Spec.locallyRingedSpaceObj R).presheaf.germ
        ((Spec.locallyRingedSpaceObj R).uliftOpensEquiv.{u + 1}.functor.obj ⊤) p trivial
        ((toSpecΓ R).hom a.down) =
      (Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial
        ((toSpecΓ R).hom a.down) := by
    congr 1
  have hgerm'' := hgerm.trans hgerm2
  have hunit : IsUnit ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.germ ⊤ ⟨p⟩ trivial
        (ULift.up ((toSpecΓ R).hom a.down))) ↔
      IsUnit ((Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial
        ((toSpecΓ R).hom a.down)) := by
    constructor
    · intro h
      rw [← hgerm'']
      exact IsUnit.map
        (LocallyRingedSpace.uliftStalkRingEquiv.{u + 1}
          (Spec.locallyRingedSpaceObj R) p).toRingHom h
    · intro h
      rw [← hgerm''] at h
      simpa using IsUnit.map
        (LocallyRingedSpace.uliftStalkRingEquiv.{u + 1}
          (Spec.locallyRingedSpaceObj R) p).symm.toRingHom h
  have step2 : ¬ IsUnit ((Spec.locallyRingedSpaceObj R).presheaf.Γgerm p
        ((toSpecΓ R).hom a.down)) ↔ a.down ∈ p.asIdeal :=
    (not_iff_not.mpr (LocallyRingedSpace.notMem_prime_iff_unit_in_stalk
      (Spec.locallyRingedSpaceObj R) _ p)).symm.trans (by
      rw [not_not]
      show a.down ∈ (PrimeSpectrum.comap (toSpecΓ R).hom
          ((Spec.locallyRingedSpaceObj R).toΓSpecFun p)).asIdeal ↔ a.down ∈ p.asIdeal
      rw [hcomap])
  rw [hbase, PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
  simp only [Ideal.mem_comap]
  rw [step1, hφ a]
  show ¬ IsUnit ((Spec.locallyRingedSpaceObj R).ulift.presheaf.germ ⊤ ⟨p⟩ trivial
      (ULift.up ((toSpecΓ R).hom a.down))) ↔ _
  rw [hunit]
  exact step2

/-- The inverse stalk isomorphism of a lifted spectrum sends the lift of a germ
downstairs to the germ of the lift upstairs. -/
private lemma uliftSpecStalkIso_inv_up_germ (R : CommRingCat.{u}) (p : PrimeSpectrum R)
    (s0 : (Spec.locallyRingedSpaceObj R).presheaf.obj (Opposite.op ⊤)) :
    (LocallyRingedSpace.uliftStalkIso.{u + 1}
        (Spec.locallyRingedSpaceObj R) p).symm.commRingCatIsoToRingEquiv
        (ULift.up ((Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial s0)) =
      (Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.germ ⊤ ⟨p⟩ trivial
        (ULift.up s0)     := by
  apply (LocallyRingedSpace.uliftStalkIso.{u + 1}
    (Spec.locallyRingedSpaceObj R) p).commRingCatIsoToRingEquiv.injective
  show (LocallyRingedSpace.uliftStalkIso.{u + 1}
      (Spec.locallyRingedSpaceObj R) p).hom
      ((LocallyRingedSpace.uliftStalkIso.{u + 1}
        (Spec.locallyRingedSpaceObj R) p).symm.hom
        (ULift.up ((Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial s0))) =
    (LocallyRingedSpace.uliftStalkIso.{u + 1}
      (Spec.locallyRingedSpaceObj R) p).hom
      ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.germ ⊤ ⟨p⟩ trivial
        (ULift.up s0))
  have hinv : (LocallyRingedSpace.uliftStalkIso.{u + 1}
        (Spec.locallyRingedSpaceObj R) p).hom
        ((LocallyRingedSpace.uliftStalkIso.{u + 1}
          (Spec.locallyRingedSpaceObj R) p).symm.hom
          (ULift.up ((Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial s0))) =
      ULift.up ((Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial s0) :=
    CategoryTheory.Iso.inv_hom_id_apply _ _
  have hg2 : (Spec.locallyRingedSpaceObj R).presheaf.germ
        ((Spec.locallyRingedSpaceObj R).uliftOpensEquiv.{u + 1}.functor.obj ⊤) p trivial
        ((ULift.up.{u + 1} s0).down) =
      (Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial s0 :=
    rfl
  rw [hinv]
  exact (congrArg ULift.up hg2.symm).trans
    (LocallyRingedSpace.germ_uliftStalkIso_hom_apply (Spec.locallyRingedSpaceObj R) ⊤ p
      trivial (ULift.up s0)).symm

/-- The local ring homomorphism at a prime of a lifted ring sends the algebra
map to the algebra map of the downstairs prime. -/
private lemma uliftSpecLocalRingHom_algebraMap (R : CommRingCat.{u}) (p : PrimeSpectrum R)
    [((uliftSpecMap R).base ⟨p⟩).asIdeal.IsPrime]
    (hIJ : ((uliftSpecMap R).base ⟨p⟩).asIdeal =
      Ideal.comap ULift.ringEquiv.toRingHom p.asIdeal)
    (a : CommRingCat.uliftFunctor.{u + 1}.obj R) :
    (Localization.localRingHom ((uliftSpecMap R).base ⟨p⟩).asIdeal p.asIdeal
        ULift.ringEquiv.toRingHom hIJ)
      (algebraMap (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        (Localization.AtPrime ((uliftSpecMap R).base ⟨p⟩).asIdeal) a) =
      algebraMap R (Localization.AtPrime p.asIdeal) a.down := by
  have hda : a.down = ULift.ringEquiv.toRingHom a := rfl
  rw [hda]
  simp only [Localization.localRingHom, IsLocalization.map_eq]

/-- The ring equivalence from the localization at a prime of a lifted ring to
the stalk of the lifted spectrum sends the algebra map to the germ of the
corresponding global section. -/
private lemma uliftSpecStalkRingEquiv_algebraMap (R : CommRingCat.{u})
    (p : PrimeSpectrum R)
    [((uliftSpecMap R).base ⟨p⟩).asIdeal.IsPrime]
    (hIJ : ((uliftSpecMap R).base ⟨p⟩).asIdeal =
      Ideal.comap ULift.ringEquiv.toRingHom p.asIdeal)
    (a : CommRingCat.uliftFunctor.{u + 1}.obj R) :
    ((Localization.localRingEquiv ((uliftSpecMap R).base ⟨p⟩).asIdeal p.asIdeal
        ULift.ringEquiv hIJ).trans
      ((StructureSheaf.stalkIso R p).toRingEquiv.trans
        (ULift.ringEquiv.symm.trans
          (LocallyRingedSpace.uliftStalkIso.{u + 1}
            (Spec.locallyRingedSpaceObj R) p).symm.commRingCatIsoToRingEquiv)))
      (algebraMap _ _ a) =
    (Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.Γgerm ⟨p⟩
      ((uliftSpecRingHom R).hom a) := by
  have hφ : (uliftSpecRingHom R).hom a = ULift.up ((toSpecΓ R).hom a.down) := by
    obtain ⟨a0⟩ := a
    exact (LocallyRingedSpace.uliftΓIso_inv_apply _ _).trans (by congr 1)
  have hA0 : ∀ t : R, algebraMap R ((structurePresheafInCommRingCat R).stalk p) t =
      (Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial ((toSpecΓ R).hom t) :=
    fun t => (DFunLike.congr_fun (congrArg (fun f => f.hom)
      (StructureSheaf.algebraMap_germ ⊤ p trivial)) t).symm
  have step2 : (StructureSheaf.stalkIso R p).toRingEquiv
      (algebraMap R (Localization.AtPrime p.asIdeal) a.down) =
      algebraMap R ((structurePresheafInCommRingCat R).stalk p) a.down := by
    show (StructureSheaf.stalkIso R p)
        (algebraMap R (Localization.AtPrime p.asIdeal) a.down) = _
    exact AlgEquiv.commutes _ _
  show (LocallyRingedSpace.uliftStalkIso.{u + 1}
        (Spec.locallyRingedSpaceObj R) p).symm.commRingCatIsoToRingEquiv
      (ULift.ringEquiv.symm ((StructureSheaf.stalkIso R p).toRingEquiv
        ((Localization.localRingHom ((uliftSpecMap R).base ⟨p⟩).asIdeal p.asIdeal
          ULift.ringEquiv.toRingHom hIJ)
          (algebraMap (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
            (Localization.AtPrime ((uliftSpecMap R).base ⟨p⟩).asIdeal) a)))) =
    (Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.Γgerm ⟨p⟩
      ((uliftSpecRingHom R).hom a)
  rw [uliftSpecLocalRingHom_algebraMap R p hIJ, step2, hA0 a.down]
  show (LocallyRingedSpace.uliftStalkIso.{u + 1}
        (Spec.locallyRingedSpaceObj R) p).symm.commRingCatIsoToRingEquiv
      (ULift.up ((Spec.locallyRingedSpaceObj R).presheaf.germ ⊤ p trivial
        ((toSpecΓ R).hom a.down))) = _
  exact (uliftSpecStalkIso_inv_up_germ R p _).trans (by
    show _ = (Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.germ ⊤ ⟨p⟩ trivial
        ((uliftSpecRingHom R).hom a)
    rw [hφ]
    rfl)

/-- The stalk isomorphism at a point of a lifted spectrum sends the algebra map
to the germ of the corresponding global section. -/
private lemma uliftSpecStalkIso_algebraMap (R : CommRingCat.{u}) (p : PrimeSpectrum R)
    [((uliftSpecMap R).base ⟨p⟩).asIdeal.IsPrime]
    (a : CommRingCat.uliftFunctor.{u + 1}.obj R) :
    (StructureSheaf.stalkIso (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        ((uliftSpecMap R).base ⟨p⟩ :
          PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))))
      (algebraMap (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        (Localization.AtPrime ((uliftSpecMap R).base ⟨p⟩).asIdeal) a) =
      (Spec.locallyRingedSpaceObj (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.Γgerm ((uliftSpecMap R).base ⟨p⟩) ((toSpecΓ _).hom a)  := by
  letI : Algebra (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
      ↥((structurePresheafInCommRingCat (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))).stalk
        ((uliftSpecMap R).base ⟨p⟩)) :=
    (StructureSheaf.toStalk (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
      ((uliftSpecMap R).base ⟨p⟩ :
        PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R)))).hom.toAlgebra
  have h1 : (StructureSheaf.stalkIso (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        ((uliftSpecMap R).base ⟨p⟩ :
          PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))))
      (algebraMap (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        (Localization.AtPrime ((uliftSpecMap R).base ⟨p⟩).asIdeal) a) =
    algebraMap (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
      ↥((structurePresheafInCommRingCat (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))).stalk
        ((uliftSpecMap R).base ⟨p⟩)) a :=
    ((@AlgEquiv.commutes _ _ _ _ _ _ _ _
      (StructureSheaf.stalkIso (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        ((uliftSpecMap R).base ⟨p⟩ :
          PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R)))) a) :
    (StructureSheaf.stalkIso (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        ((uliftSpecMap R).base ⟨p⟩ :
          PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))))
      (algebraMap (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
        (Localization.AtPrime ((uliftSpecMap R).base ⟨p⟩).asIdeal) a) =
    algebraMap (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
      ↥((structurePresheafInCommRingCat (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))).stalk
        ((uliftSpecMap R).base ⟨p⟩)) a)
  have h2 : StructureSheaf.toStalk _
        ((uliftSpecMap R).base ⟨p⟩ :
          PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))) a =
      (Spec.locallyRingedSpaceObj (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.Γgerm ((uliftSpecMap R).base ⟨p⟩) ((toSpecΓ _).hom a) :=
    (DFunLike.congr_fun (congrArg (fun f => f.hom)
      (StructureSheaf.algebraMap_germ ⊤
        ((uliftSpecMap R).base ⟨p⟩ :
          PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))) trivial)) a).symm
  exact h1.trans h2

/-- The stalk map of the canonical map to a lifted spectrum sends the germ of a
global section pulled back from the lifted ring to the corresponding germ. -/
private lemma uliftSpecMap_stalkMap_Γgerm (R : CommRingCat.{u}) (p : PrimeSpectrum R)
    (a : CommRingCat.uliftFunctor.{u + 1}.obj R) :
    ((uliftSpecMap R).stalkMap ⟨p⟩).hom
        ((Spec.locallyRingedSpaceObj
          (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.Γgerm
          ((uliftSpecMap R).base ⟨p⟩) ((toSpecΓ _).hom a)) =
      (Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.Γgerm ⟨p⟩
        ((uliftSpecRingHom R).hom a) := by
  have hcapp : ∀ s : (Spec.locallyRingedSpaceObj
      (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.obj (Opposite.op ⊤),
      ((uliftSpecMap R).c.app (Opposite.op ⊤)) s =
        (LocallyRingedSpace.Γ.map (uliftSpecMap R).op) s :=
    fun s => by simp only [LocallyRingedSpace.Γ_map, Quiver.Hom.unop_op]; rfl
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (PresheafedSpace.stalkMap_germ (uliftSpecMap R).toHom ⊤ ⟨p⟩ trivial)
    ((toSpecΓ _).hom a)
  simp only [CommRingCat.comp_apply] at h
  have h2 : ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.germ
        ((Opens.map (uliftSpecMap R).base).obj ⊤) ⟨p⟩ trivial)
      (((uliftSpecMap R).c.app (Opposite.op ⊤)) ((toSpecΓ _).hom a)) =
    ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.germ
        ((Opens.map (uliftSpecMap R).base).obj ⊤) ⟨p⟩ trivial)
      ((uliftSpecRingHom R).hom a) :=
    congrArg _ ((hcapp _).trans (uliftSpecMap_Γ_map_apply R a))
  exact h.trans h2

/-- The stalk maps of the canonical map to a lifted spectrum are isomorphisms. -/
private lemma uliftSpecMap_stalkMap_isIso (R : CommRingCat.{u}) (p : PrimeSpectrum R) :
    IsIso ((uliftSpecMap R).stalkMap ⟨p⟩) := by
  letI : Algebra (CommRingCat.uliftFunctor.{u + 1}.obj R)
      ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.stalk ⟨p⟩) :=
    (((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.Γgerm ⟨p⟩).hom.comp
      (uliftSpecRingHom R).hom).toAlgebra
  letI : Algebra (CommRingCat.uliftFunctor.{u + 1}.obj R)
      ((Spec.locallyRingedSpaceObj (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.stalk
        ((uliftSpecMap R).base ⟨p⟩)) :=
    (((Spec.locallyRingedSpaceObj
        (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.Γgerm
        ((uliftSpecMap R).base ⟨p⟩)).hom.comp
      (toSpecΓ (CommRingCat.uliftFunctor.{u + 1}.obj R)).hom).toAlgebra
  have hIJ : ((uliftSpecMap R).base ⟨p⟩).asIdeal =
      Ideal.comap ULift.ringEquiv.toRingHom p.asIdeal := by
    rw [uliftSpecMap_base_apply]
    rfl
  haveI : ((uliftSpecMap R).base ⟨p⟩).asIdeal.IsPrime := PrimeSpectrum.isPrime _
  have Ψ : Localization.AtPrime ((uliftSpecMap R).base ⟨p⟩).asIdeal ≃ₐ[
        CommRingCat.uliftFunctor.{u + 1}.obj R]
      ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.stalk ⟨p⟩) :=
    AlgEquiv.ofCommutes
      ((Localization.localRingEquiv ((uliftSpecMap R).base ⟨p⟩).asIdeal p.asIdeal
          ULift.ringEquiv hIJ).trans
        ((StructureSheaf.stalkIso R p).toRingEquiv.trans
          (ULift.ringEquiv.symm.trans
            (LocallyRingedSpace.uliftStalkIso.{u + 1}
              (Spec.locallyRingedSpaceObj R) p).symm.commRingCatIsoToRingEquiv)))
      (fun a => uliftSpecStalkRingEquiv_algebraMap R p hIJ a)
  haveI : IsLocalization.AtPrime
      ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.stalk ⟨p⟩)
      ((uliftSpecMap R).base ⟨p⟩).asIdeal :=
    IsLocalization.isLocalization_of_algEquiv _ Ψ
  have Ψ2 : Localization.AtPrime ((uliftSpecMap R).base ⟨p⟩).asIdeal ≃ₐ[
        CommRingCat.uliftFunctor.{u + 1}.obj R]
      ↥((Spec.locallyRingedSpaceObj
        (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.stalk
        ((uliftSpecMap R).base ⟨p⟩)) :=
    StructureSheaf.stalkIso (↥(CommRingCat.uliftFunctor.{u + 1}.obj R))
      ((uliftSpecMap R).base ⟨p⟩ :
        PrimeSpectrum.Top (↥(CommRingCat.uliftFunctor.{u + 1}.obj R)))
  haveI : IsLocalization.AtPrime
      ((Spec.locallyRingedSpaceObj (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.stalk
        ((uliftSpecMap R).base ⟨p⟩)) ((uliftSpecMap R).base ⟨p⟩).asIdeal :=
    IsLocalization.isLocalization_of_algEquiv _ Ψ2
  have hcomm : ∀ a : CommRingCat.uliftFunctor.{u + 1}.obj R,
      ((uliftSpecMap R).stalkMap ⟨p⟩).hom
          (algebraMap _
            ((Spec.locallyRingedSpaceObj
              (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.stalk
              ((uliftSpecMap R).base ⟨p⟩)) a) =
        algebraMap _ ((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.stalk ⟨p⟩) a :=
    fun a => uliftSpecMap_stalkMap_Γgerm R p a
  have heq : ({ toRingHom := ((uliftSpecMap R).stalkMap ⟨p⟩).hom, commutes' := hcomm } :
        ↥((Spec.locallyRingedSpaceObj
            (CommRingCat.uliftFunctor.{u + 1}.obj R)).presheaf.stalk
            ((uliftSpecMap R).base ⟨p⟩))
          →ₐ[CommRingCat.uliftFunctor.{u + 1}.obj R]
          ↥((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.presheaf.stalk ⟨p⟩)) =
      (Ψ2.symm.trans Ψ).toAlgHom := by
    apply IsLocalization.algHom_ext ((uliftSpecMap R).base ⟨p⟩).asIdeal.primeCompl
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, Algebra.algHom_apply]
    exact hcomm a |>.trans (AlgEquiv.commutes _ a).symm
  have hI : (uliftSpecMap R).stalkMap ⟨p⟩ =
      (Ψ2.symm.trans Ψ).toCommRingCatIso.hom := by
    ext x
    exact DFunLike.congr_fun heq x
  rw [hI]
  infer_instance

/-- The underlying continuous map of the canonical map to a lifted spectrum is
an open embedding. -/
private lemma uliftSpecMap_base_eq_homeomorph (R : CommRingCat.{u}) :
    ⇑(uliftSpecMap R).base =
      (PrimeSpectrum.homeomorphOfRingEquiv ULift.ringEquiv.symm) ∘
        (Homeomorph.ulift : ULift.{u + 1} (PrimeSpectrum R) ≃ₜ PrimeSpectrum R) := by
  funext ⟨p⟩
  exact uliftSpecMap_base_apply R p

private lemma uliftSpecMap_base_isOpenEmbedding (R : CommRingCat.{u}) :
    Topology.IsOpenEmbedding (uliftSpecMap R).base := by
  have h1 := (PrimeSpectrum.homeomorphOfRingEquiv
    (ULift.ringEquiv (R := ↥R)).symm).isOpenEmbedding
  have h2 := (Homeomorph.ulift : ULift.{u + 1} (PrimeSpectrum R) ≃ₜ
    PrimeSpectrum R).isOpenEmbedding
  have hcomp := h1.comp h2
  rw [uliftSpecMap_base_eq_homeomorph]
  exact hcomp

/-- The underlying continuous map of the canonical map to a lifted spectrum is
surjective. -/
private lemma uliftSpecMap_base_surjective (R : CommRingCat.{u}) :
    Function.Surjective (uliftSpecMap R).base := by
  intro q
  refine ⟨⟨PrimeSpectrum.comap ULift.ringEquiv.symm.toRingHom q⟩, ?_⟩
  rw [uliftSpecMap_base_apply]
  exact (PrimeSpectrum.homeomorphOfRingEquiv ULift.ringEquiv.symm).right_inv q

/-- The universe lift of a spectrum is the spectrum of the lifted ring. -/
private noncomputable def uliftSpecIso (R : CommRingCat.{u}) :
    (Spec.locallyRingedSpaceObj R).ulift.{u + 1} ≅
      Spec.locallyRingedSpaceObj (CommRingCat.uliftFunctor.{u + 1}.obj R) := by
  haveI : ∀ p : ↥((Spec.locallyRingedSpaceObj R).ulift.{u + 1}.toTopCat),
      IsIso ((uliftSpecMap R).stalkMap p) := by
    intro p
    obtain ⟨p⟩ := p
    exact uliftSpecMap_stalkMap_isIso R p
  haveI : LocallyRingedSpace.IsOpenImmersion (uliftSpecMap R) :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso _
      (uliftSpecMap_base_isOpenEmbedding R)
  haveI : Epi (uliftSpecMap R).base :=
    (TopCat.epi_iff_surjective _).mpr (uliftSpecMap_base_surjective R)
  haveI : IsIso (uliftSpecMap R) :=
    LocallyRingedSpace.IsOpenImmersion.to_iso _
  exact asIso (uliftSpecMap R)

/-- The universe lift of a restriction to an open is the restriction of the
universe lift to the corresponding open. -/
private noncomputable def uliftRestrictIso (Y : LocallyRingedSpace.{u}) (V : Opens ↥Y) :
    (Y.restrict V.isOpenEmbedding).ulift.{u + 1} ≅
      (Y.ulift.{u + 1}).restrict ((uliftOpensEquiv ↥Y).inverse.obj V).isOpenEmbedding := by
  have hW : ∀ y : ↥Y, ULift.up.{u + 1} y ∈ ((uliftOpensEquiv ↥Y).inverse.obj V).carrier ↔
      y ∈ V.carrier := by
    intro y
    show ULift.up.{u + 1} y ∈ ULift.up.{u + 1} '' V.carrier ↔ y ∈ V.carrier
    constructor
    · rintro ⟨x, hx, h⟩
      have hxy : x = y := congrArg ULift.down h
      subst hxy
      exact hx
    · intro hy
      exact ⟨y, hy, rfl⟩
  let fA : (Y.restrict V.isOpenEmbedding).ulift.{u + 1} ⟶ Y.ulift.{u + 1} :=
    LocallyRingedSpace.uliftMap.{u + 1} (Y.ofRestrict V.isOpenEmbedding)
  let fB : (Y.ulift.{u + 1}).restrict ((uliftOpensEquiv ↥Y).inverse.obj V).isOpenEmbedding ⟶
      Y.ulift.{u + 1} :=
    (Y.ulift.{u + 1}).ofRestrict ((uliftOpensEquiv ↥Y).inverse.obj V).isOpenEmbedding
  haveI : LocallyRingedSpace.IsOpenImmersion fA :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      (LocallyRingedSpace.uliftMap.{u + 1} (Y.ofRestrict V.isOpenEmbedding)))
  haveI : LocallyRingedSpace.IsOpenImmersion fB :=
    inferInstanceAs (LocallyRingedSpace.IsOpenImmersion
      ((Y.ulift.{u + 1}).ofRestrict ((uliftOpensEquiv ↥Y).inverse.obj V).isOpenEmbedding))
  have hrA : Set.range ⇑fA.base = ULift.up.{u + 1} '' V.carrier := by
    ext ⟨y⟩
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.down.val, a.down.property, ha⟩
    · rintro ⟨x, hx, h⟩
      have hxy : x = y := congrArg ULift.down h
      subst hxy
      exact ⟨ULift.up.{u + 1} ⟨x, hx⟩, rfl⟩
  have hrB : Set.range ⇑fB.base = ULift.up.{u + 1} '' V.carrier := by
    ext ⟨y⟩
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a.val.down, (hW a.val.down).mp a.property,
        congrArg ULift.up (congrArg ULift.down ha)⟩
    · rintro ⟨x, hx, h⟩
      have hxy : x = y := congrArg ULift.down h
      subst hxy
      exact ⟨⟨ULift.up.{u + 1} x, (hW x).mpr hx⟩, rfl⟩
  have hrange : Set.range ⇑fA.base ⊆ Set.range ⇑fB.base := by
    intro x hx
    rw [hrA] at hx
    rw [hrB]
    exact hx
  have hrange' : Set.range ⇑fB.base ⊆ Set.range ⇑fA.base := by
    intro x hx
    rw [hrB] at hx
    rw [hrA]
    exact hx
  refine {
    hom := LocallyRingedSpace.IsOpenImmersion.lift fB fA hrange
    inv := LocallyRingedSpace.IsOpenImmersion.lift fA fB hrange'
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · rw [← CategoryTheory.cancel_mono fA, CategoryTheory.Category.assoc,
      LocallyRingedSpace.IsOpenImmersion.lift_fac,
      LocallyRingedSpace.IsOpenImmersion.lift_fac, CategoryTheory.Category.id_comp]
  · rw [← CategoryTheory.cancel_mono fB, CategoryTheory.Category.assoc,
      LocallyRingedSpace.IsOpenImmersion.lift_fac,
      LocallyRingedSpace.IsOpenImmersion.lift_fac, CategoryTheory.Category.id_comp]

/-- The universe lift of a locally ringed space, as defined here, is the
universe lift of TauCeti. -/
private lemma locallyRingedSpaceULift_eq_ulift (Y : LocallyRingedSpace.{u}) :
    locallyRingedSpaceULift Y = Y.ulift.{u + 1} := by
  unfold locallyRingedSpaceULift LocallyRingedSpace.ulift LocallyRingedSpace.uliftPresheaf
  congr
  refine CategoryTheory.Functor.ext (fun U => ?_) (fun U V f => Subsingleton.elim _ _)
  apply Opens.ext
  ext x
  simp only [uliftOpensFunctor, Opens.mem_mk, SetLike.mem_coe,
    LocallyRingedSpace.mem_uliftOpensEquiv_functor_obj]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (LocallyRingedSpace.mem_uliftOpensEquiv_functor_obj (X := Y) (U := U)
      (x := y.down)).mpr (by exact hy)
  · intro hx
    exact ⟨ULift.up x, hx, rfl⟩

/-- Every point of the lifted locally ringed space of a scheme has a neighbourhood
isomorphic to the spectrum of a lifted ring. -/
private lemma locallyRingedSpaceULift_local_affine (X : Scheme.{u}) :
    ∀ x : ↥(TopCat.of (ULift.{u + 1} ↥X)),
      ∃ (U : @OpenNhds (TopCat.of (ULift.{u + 1} ↥X)) x) (R : CommRingCat.{u + 1}),
        Nonempty ((locallyRingedSpaceULift X.toLocallyRingedSpace).restrict
          U.isOpenEmbedding ≅ Spec.toLocallyRingedSpace.obj (Opposite.op R)) := by
  intro x
  obtain ⟨x0⟩ := x
  obtain ⟨U0, R0, ⟨e⟩⟩ := X.local_affine x0
  set U : @OpenNhds (TopCat.of (ULift.{u + 1} ↥X)) ⟨x0⟩ :=
    ⟨(uliftOpensEquiv ↥X.toLocallyRingedSpace).inverse.obj U0.val,
      ⟨x0, U0.property, rfl⟩⟩ with hU
  refine ⟨U, HodgeAtoms.commRingUniverseLift.{u + 1, u}.obj R0, ⟨?_⟩⟩
  have hEq : (locallyRingedSpaceULift X.toLocallyRingedSpace).restrict U.isOpenEmbedding =
      (X.toLocallyRingedSpace.ulift.{u + 1}).restrict
        ((uliftOpensEquiv ↥X.toLocallyRingedSpace).inverse.obj U0.val).isOpenEmbedding := by
    congr
    exact locallyRingedSpaceULift_eq_ulift _
  exact (eqToIso hEq).trans ((uliftRestrictIso X.toLocallyRingedSpace U0.val).symm.trans
    ((⟨LocallyRingedSpace.uliftMap.{u + 1} e.hom, LocallyRingedSpace.uliftMap.{u + 1} e.inv,
      (LocallyRingedSpace.uliftMap_comp _ _).symm.trans
        ((congrArg LocallyRingedSpace.uliftMap.{u + 1} (Iso.hom_inv_id e)).trans
          LocallyRingedSpace.uliftMap_id),
      (LocallyRingedSpace.uliftMap_comp _ _).symm.trans
        ((congrArg LocallyRingedSpace.uliftMap.{u + 1} (Iso.inv_hom_id e)).trans
          LocallyRingedSpace.uliftMap_id)⟩ :
        (X.toLocallyRingedSpace.restrict U0.val.isOpenEmbedding).ulift.{u + 1} ≅
          (Spec.locallyRingedSpaceObj R0).ulift.{u + 1}).trans (uliftSpecIso R0)))

/-- The universe lift of a scheme. -/
@[blueprint "scheme_universe_lift"]
def schemeULift (X : Scheme.{u}) : Scheme.{u + 1} where
  toLocallyRingedSpace := locallyRingedSpaceULift X.toLocallyRingedSpace
  local_affine := locallyRingedSpaceULift_local_affine X

/-- The universe lift of a morphism of schemes. -/
@[blueprint "scheme_universe_lift_map"]
noncomputable def schemeULiftMap {X S : Scheme.{u}} (f : X ⟶ S) :
    schemeULift X ⟶ schemeULift S where
  toLRSHom' := locallyRingedSpaceULiftMap f.toLRSHom

/-- The opens of the lifted scheme are equivalent to the lifted Zariski site of the
original scheme. -/
def schemeOpensEquiv (X : Scheme.{u}) :
    Opens (ULift.{u + 1} ↥X) ≌ AsSmall.{u + 1} X.Opens :=
  (uliftOpensEquiv ↥X).trans AsSmall.equiv

private lemma schemeOpensEquiv_functor_isContinuous (X : Scheme.{u}) :
    (schemeOpensEquiv X).functor.IsContinuous (Opens.grothendieckTopology ↥(schemeULift X))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) := by
  haveI : (schemeOpensEquiv X).functor.IsEquivalence :=
    inferInstanceAs ((schemeOpensEquiv X).functor.IsEquivalence)
  haveI : RepresentablyFlat (schemeOpensEquiv X).functor := by infer_instance
  show (schemeOpensEquiv X).functor.IsContinuous
    (Opens.grothendieckTopology (ULift.{u + 1} ↥X)) _
  rw [Functor.isContinuous_iff_coverPreserving]
  have h1 := uliftOpensFunctor_isCoverPreserving ↥X
  have h2 : (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.IsContinuous
      (Opens.grothendieckTopology ↥X)
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) := by
    rw [← Functor.le_inducedTopology_iff]
    exact le_of_eq (Stacks.CategoryTheory.inducedTopology_symm_of_equivalence
      (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).symm _ _ rfl).symm
  haveI : (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.IsEquivalence :=
    inferInstanceAs ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.IsEquivalence)
  haveI : RepresentablyFlat (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor := by
    infer_instance
  have hCP2 : CoverPreserving (Opens.grothendieckTopology ↥X)
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor :=
    Functor.isContinuous_iff_coverPreserving.mp h2
  exact CoverPreserving.comp (J := _) (K := _) (L := _) h1 hCP2

private lemma schemeOpensEquiv_inverse_isContinuous (X : Scheme.{u}) :
    (schemeOpensEquiv X).inverse.IsContinuous
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥(schemeULift X)) := by
  haveI : (schemeOpensEquiv X).inverse.IsEquivalence :=
    inferInstanceAs ((schemeOpensEquiv X).inverse.IsEquivalence)
  haveI : RepresentablyFlat (schemeOpensEquiv X).inverse := by infer_instance
  show (schemeOpensEquiv X).inverse.IsContinuous _
    (Opens.grothendieckTopology (ULift.{u + 1} ↥X))
  rw [Functor.isContinuous_iff_coverPreserving]
  have hCPinv : CoverPreserving (Opens.grothendieckTopology ↥X)
      (Opens.grothendieckTopology (ULift.{u + 1} ↥X)) (uliftOpensInvFunctor ↥X) := by
    refine ⟨fun {U S} hS => ?_⟩
    rw [Opens.mem_grothendieckTopology] at hS ⊢
    intro x hx
    obtain ⟨y, hyU, rfl⟩ := hx
    obtain ⟨V, f, hfS, hyV⟩ := hS y hyU
    exact ⟨(uliftOpensInvFunctor ↥X).obj V, (uliftOpensInvFunctor ↥X).map f,
      ⟨V, f, 𝟙 _, hfS, by simp⟩, ⟨y, hyV, rfl⟩⟩
  have hCPdown : CoverPreserving
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥X)
      (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse := by
    haveI : (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.IsEquivalence :=
      inferInstanceAs
        ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.IsEquivalence)
    haveI : RepresentablyFlat
        (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse := by
      infer_instance
    rw [← Functor.isContinuous_iff_coverPreserving]
    infer_instance
  exact CoverPreserving.comp (J := _) (K := _) (L := _) hCPdown hCPinv

private instance schemeOpensEquiv_functor_isContinuous_inst (X : Scheme.{u}) :
    (schemeOpensEquiv X).functor.IsContinuous (Opens.grothendieckTopology ↥(schemeULift X))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) :=
  schemeOpensEquiv_functor_isContinuous X

private instance schemeOpensEquiv_inverse_isContinuous_inst (X : Scheme.{u}) :
    (schemeOpensEquiv X).inverse.IsContinuous
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥(schemeULift X)) :=
  schemeOpensEquiv_inverse_isContinuous X

private instance schemeOpensEquiv_functor_isCocontinuous_inst (X : Scheme.{u}) :
    (schemeOpensEquiv X).functor.IsCocontinuous (Opens.grothendieckTopology ↥(schemeULift X))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) :=
  ((schemeOpensEquiv X).toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr
    (Functor.isContinuous_iff_coverPreserving.mp (schemeOpensEquiv_inverse_isContinuous X))

private instance schemeOpensEquiv_symm_inverse_isContinuous_inst (X : Scheme.{u}) :
    (schemeOpensEquiv X).symm.inverse.IsContinuous (Opens.grothendieckTopology ↥(schemeULift X))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) :=
  schemeOpensEquiv_functor_isContinuous X

/-- Naturality of the ring identifications for the lifted structure sheaf. -/
private lemma schemeULiftRingTransport_naturality (X : Scheme.{u}) :
    ∀ {Y Y' : (Opens ↥(schemeULift X))ᵒᵖ} (f : Y ⟶ Y')
      (x : ↥(((schemeULift X).ringCatSheaf).obj.obj Y)),
      (RingEquiv.refl _) (RingCat.Hom.hom (((schemeULift X).ringCatSheaf).obj.map f) x) =
        RingCat.Hom.hom
          (((TauCeti.SheafOfModules.ringCatSheaf
            (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map
            ((schemeOpensEquiv X).functor.op.map f))) ((RingEquiv.refl _) x) := by
  intro Y Y' f x
  rfl

/-- The ring transport matching the structure sheaf of the lifted scheme with the
lifted Zariski ring sheaf. -/
private noncomputable def schemeULiftRingTransport (X : Scheme.{u}) :
    Stacks.UniverseLift.RingTransport (schemeOpensEquiv X).symm
      ((TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj)
      ((schemeULift X).ringCatSheaf.obj) where
  iso _ := ULift.ringEquiv.trans ULift.ringEquiv.symm
  naturality := schemeULiftRingTransport_naturality X

/-- The equivalence of module categories between the lifted Zariski site and the
lifted scheme, induced by the ring transport. -/
noncomputable def schemeULiftModuleEquiv (X : Scheme.{u}) :
    SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) ≌
      (schemeULift X).Modules := by
  haveI : (schemeOpensEquiv X).symm.functor.IsContinuous
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥(schemeULift X)) :=
    schemeOpensEquiv_inverse_isContinuous X
  haveI : (schemeOpensEquiv X).symm.inverse.IsContinuous
      (Opens.grothendieckTopology ↥(schemeULift X))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) :=
    schemeOpensEquiv_functor_isContinuous X
  exact (schemeULiftRingTransport X).sheafEquivalence

set_option backward.isDefEq.respectTransparency false in
/-- Quasi-coherence on site is preserved and reflected by the module equivalence
to the lifted scheme. -/
theorem schemeULiftModuleEquiv_isQuasicoherentOnSite_iff (X : Scheme.{u})
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :
    Stacks.SheafOfModules.IsQuasicoherentOnSite M ↔
      Stacks.SheafOfModules.IsQuasicoherentOnSite
        ((schemeULiftModuleEquiv X).functor.obj M) := by
  haveI hc_f : (schemeOpensEquiv X).functor.IsContinuous
      (Opens.grothendieckTopology ↥(schemeULift X))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) :=
    schemeOpensEquiv_functor_isContinuous X
  haveI hc_i : (schemeOpensEquiv X).inverse.IsContinuous
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥(schemeULift X)) :=
    schemeOpensEquiv_inverse_isContinuous X
  haveI : RepresentablyFlat (schemeOpensEquiv X).functor := inferInstance
  haveI : RepresentablyFlat (schemeOpensEquiv X).inverse := inferInstance
  haveI dense : (schemeOpensEquiv X).inverse.IsDenseSubsite
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥(schemeULift X)) := by
    haveI coc1 : (schemeOpensEquiv X).symm.functor.IsCocontinuous _ _ :=
      ((schemeOpensEquiv X).symm.toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr
        (Functor.isContinuous_iff_coverPreserving.mp hc_f)
    haveI coc2 : (schemeOpensEquiv X).symm.inverse.IsCocontinuous _ _ :=
      ((schemeOpensEquiv X).toAdjunction.isCocontinuous_iff_coverPreserving _ _).mpr
        (Functor.isContinuous_iff_coverPreserving.mp hc_i)
    exact Equivalence.isDenseSubsite_functor_of_isCocontinuous _ _ (schemeOpensEquiv X).symm
  let τp : (schemeULift X).ringCatSheaf.obj ≅
      (@Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).obj :=
    NatIso.ofComponents (F := (schemeULift X).ringCatSheaf.obj) (G := (@Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).obj)
      (fun Y => (RingEquiv.toRingCatIso ((schemeULiftRingTransport X).iso Y) :
        (schemeULift X).ringCatSheaf.obj.obj Y ≅ (@Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)).obj.obj Y))
      (by
        intro Y Y' f
        ext r
        exact (schemeULiftRingTransport X).naturality f r)
  let τiso : (schemeULift X).ringCatSheaf ≅
      @Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) :=
    InducedCategory.isoMk τp
  haveI : IsIso τiso.hom := τiso.isIso_hom
  haveI : IsIso τiso.inv := τiso.symm.isIso_hom
  letI : Category.{u + 1, u + 2} (SheafOfModules.{u + 1} (schemeULift X).ringCatSheaf) :=
    SheafOfModules.instCategory
  letI : Category.{u + 1, u + 2} (SheafOfModules.{u + 1}
      (@Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))) :=
    SheafOfModules.instCategory
  have key : ∀ N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1),
      (schemeULiftModuleEquiv X).functor.obj N ≅
        (SheafOfModules.restrictScalars.{u + 1, u + 1, u + 1, u + 1} τiso.hom).obj
          ((SheafOfModules.pushforward.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} (𝟙 (@Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)))).obj N) :=
    fun N => (SheafOfModules.fullyFaithfulForget _).preimageIso
      (PresheafOfModules.isoMk (fun Y =>
        LinearEquiv.toModuleIso (R := ((schemeULift X).ringCatSheaf.obj.obj Y))
          (X₁ := ((schemeULiftModuleEquiv X).functor.obj N).val.obj Y)
          (X₂ := ((SheafOfModules.restrictScalars τiso.hom).obj
            ((SheafOfModules.pushforward (𝟙 (@Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)))).obj N)).val.obj Y)
          (m₁ := ModuleCat.isModule _)
          (m₂ := ModuleCat.isModule _)
          { toFun := fun x => x
            map_add' := fun x y => rfl
            map_smul' := fun r x => by
              show ((schemeULiftRingTransport X).iso Y r) • x =
                (τiso.hom.hom.app Y r) • x
              congr 1
            invFun := fun x => x
            left_inv := fun x => rfl
            right_inv := fun x => rfl }) (by
        intro Y Y' f
        ext x
        rfl))
  constructor
  · intro hM
    refine Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso (key M).symm ?_
    refine Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso
      τiso.hom _ ?_
    exact Stacks.SheafOfModules.SiteTransport.isQuasicoherentOnSite_transport'.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} (schemeOpensEquiv X) _ M hM
  · intro hM
    have h1 := Stacks.SheafOfModules.isQuasicoherentOnSite_restrictScalars_of_isIso
      τiso.inv _ hM
    have h2 : (SheafOfModules.restrictScalars.{u + 1, u + 1, u + 1, u + 1} τiso.inv).obj
        ((schemeULiftModuleEquiv X).functor.obj M) ≅
        (SheafOfModules.pushforward.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} (𝟙 (@Stacks.SheafOfModules.reindexRing _ _ _ _ _ _ (schemeOpensEquiv X) hc_f (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)))).obj M :=
      (SheafOfModules.restrictScalars.{u + 1, u + 1, u + 1, u + 1} τiso.inv).mapIso (key M) ≪≫
        Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId τiso.inv τiso.hom
          τiso.inv_hom_id _
    exact Stacks.SheafOfModules.SiteTransport.isQuasicoherentOnSite_of_transport'.{u + 1, u + 1, u + 1, u + 1, u + 1, u + 1} (schemeOpensEquiv X) _ M
      (Stacks.SheafOfModules.IsQuasicoherentOnSite.of_iso h2 h1)


instance induced_hasWeakSheafify_inst (X : Scheme.{u}) :
    HasWeakSheafify
      ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
        (Opens.grothendieckTopology ↥X))
      AddCommGrpCat.{u + 1} := by
  haveI : CategoryTheory.EssentiallySmall.{u + 1} (AsSmall.{u + 1} X.Opens) :=
    CategoryTheory.EssentiallySmall.mk' CategoryTheory.Equivalence.refl
  haveI : HasSheafify
      ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
        (Opens.grothendieckTopology ↥X))
      AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall _
  infer_instance

instance induced_wEqualsLocallyBijective_inst (X : Scheme.{u}) :
    ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology ↥X)).WEqualsLocallyBijective
      AddCommGrpCat.{u + 1} := by
  haveI : CategoryTheory.EssentiallySmall.{u + 1} X.Opens :=
    CategoryTheory.EssentiallySmall.mk'
      (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens)
  haveI : HasSheafify (Opens.grothendieckTopology ↥X) AddCommGrpCat.{u + 1} :=
    Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall _
  haveI : (Opens.grothendieckTopology ↥X).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    Stacks.AlgebraicGeometry.Scheme.Hom.wEqualsLocallyBijective_opens_anyUniverse.{u, u + 1} X
  exact Stacks.CategoryTheory.Functor.wEqualsLocallyBijective_inducedTopology _ _

private instance schemeOpensEquiv_symm_symm_inverse_isContinuous_inst (X : Scheme.{u}) :
    (schemeOpensEquiv X).symm.symm.inverse.IsContinuous
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥(schemeULift X)) :=
  schemeOpensEquiv_inverse_isContinuous X

/-- The structure-sheaf comparison map for the universe lift: the ring map from the
structure sheaf of the lifted scheme to the pushforward of the lifted Zariski ring
sheaf along the opens equivalence, given sectionwise by the ring isomorphisms of
`schemeULiftRingTransport`. -/
private noncomputable def schemeULiftRingMap (X : Scheme.{u}) :
    (schemeULift X).ringCatSheaf ⟶
      ((schemeOpensEquiv X).functor.sheafPushforwardContinuous RingCat.{u + 1}
        (Opens.grothendieckTopology ↥(schemeULift X))
        (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))).obj
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) where
  hom :=
    { app := fun Y => RingCat.ofHom ((schemeULiftRingTransport X).iso Y).toRingHom
      naturality := by
        intro Y Y' f
        ext r
        exact (schemeULiftRingTransport X).naturality f r }

/-- The functor of `schemeULiftModuleEquiv` is additive. -/
instance schemeULiftModuleEquiv_functor_additive (X : Scheme.{u}) :
    (schemeULiftModuleEquiv X).functor.Additive :=
  (schemeULiftRingTransport X).sheafFunctor_additive

/-- The inverse functor of `schemeULiftModuleEquiv` is additive. -/
instance schemeULiftModuleEquiv_inverse_additive (X : Scheme.{u}) :
    (schemeULiftModuleEquiv X).inverse.Additive :=
  (schemeULiftRingTransport X).symm.sheafFunctor_additive

/-- The tensor comparison for the module equivalence to the lifted scheme at a pair
of sheaves of modules: transporting the tensor product from the lifted Zariski site
to the lifted scheme. -/
private noncomputable def schemeULiftTensorIso (X : Scheme.{u})
    (a b : SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :
    (schemeULiftModuleEquiv X).functor.obj
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj a).obj b) ≅
      ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift X).sheaf).obj
        ((schemeULiftModuleEquiv X).functor.obj a)).obj
        ((schemeULiftModuleEquiv X).functor.obj b) :=
  @Stacks.SheafOfModules.pushforwardSheafTensorIso _ _ _ _
    (Opens.grothendieckTopology ↥(schemeULift X))
    ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology ↥X))
    (schemeOpensEquiv X).functor (schemeOpensEquiv_functor_isContinuous X)
    (schemeOpensEquiv_functor_isCocontinuous_inst X) (schemeULift X).sheaf
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (schemeULiftRingMap X)
    (fun Y =>
      ⟨RingCat.ofHom ((schemeULiftRingTransport X).iso Y).symm.toRingHom, by
        ext r
        show ((schemeULiftRingTransport X).iso Y).symm (((schemeULiftRingTransport X).iso Y) r) = r
        exact RingEquiv.symm_apply_apply _ _, by
        ext r
        show ((schemeULiftRingTransport X).iso Y)
          (((schemeULiftRingTransport X).iso Y).symm r) = r
        exact RingEquiv.apply_symm_apply _ _⟩)
    inferInstance inferInstance (induced_hasWeakSheafify_inst X)
    (induced_wEqualsLocallyBijective_inst X) a b

private lemma schemeULiftTensorIso_naturality_left (X : Scheme.{u})
    {a a' : SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
    (f : a ⟶ a') (b : SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :
    (schemeULiftModuleEquiv X).functor.map
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).map f).app b) ≫
      (schemeULiftTensorIso X a' b).hom =
    (schemeULiftTensorIso X a b).hom ≫
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift X).sheaf).map
        ((schemeULiftModuleEquiv X).functor.map f)).app
        ((schemeULiftModuleEquiv X).functor.obj b)) := by
  have hφ : ∀ Y, IsIso ((schemeULiftRingMap X).hom.app Y) := fun Y =>
    ⟨RingCat.ofHom ((schemeULiftRingTransport X).iso Y).symm.toRingHom, by
      ext r
      show ((schemeULiftRingTransport X).iso Y).symm (((schemeULiftRingTransport X).iso Y) r) = r
      exact RingEquiv.symm_apply_apply _ _, by
      ext r
      show ((schemeULiftRingTransport X).iso Y)
        (((schemeULiftRingTransport X).iso Y).symm r) = r
      exact RingEquiv.apply_symm_apply _ _⟩
  have h := @Stacks.SheafOfModules.pushforwardSheafTensorIso_hom_naturality _ _ _ _
    (Opens.grothendieckTopology ↥(schemeULift X))
    ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology ↥X))
    (schemeOpensEquiv X).functor (schemeOpensEquiv_functor_isContinuous X)
    (schemeOpensEquiv_functor_isCocontinuous_inst X) (schemeULift X).sheaf
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (schemeULiftRingMap X) hφ
    inferInstance inferInstance (induced_hasWeakSheafify_inst X)
    (induced_wEqualsLocallyBijective_inst X) a a' b b f (𝟙 b)
  simp only [CategoryTheory.Functor.map_id, CategoryTheory.Category.comp_id] at h
  exact h

private lemma schemeULiftTensorIso_naturality_right (X : Scheme.{u})
    (a : SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    {b b' : SheafOfModules.{u + 1}
      (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
    (g : b ⟶ b') :
    (schemeULiftModuleEquiv X).functor.map
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj a).map g) ≫
      (schemeULiftTensorIso X a b').hom =
    (schemeULiftTensorIso X a b).hom ≫
      (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
          (schemeULift X).sheaf).obj ((schemeULiftModuleEquiv X).functor.obj a)).map
        ((schemeULiftModuleEquiv X).functor.map g)) := by
  have hφ : ∀ Y, IsIso ((schemeULiftRingMap X).hom.app Y) := fun Y =>
    ⟨RingCat.ofHom ((schemeULiftRingTransport X).iso Y).symm.toRingHom, by
      ext r
      show ((schemeULiftRingTransport X).iso Y).symm (((schemeULiftRingTransport X).iso Y) r) = r
      exact RingEquiv.symm_apply_apply _ _, by
      ext r
      show ((schemeULiftRingTransport X).iso Y)
        (((schemeULiftRingTransport X).iso Y).symm r) = r
      exact RingEquiv.apply_symm_apply _ _⟩
  have h := @Stacks.SheafOfModules.pushforwardSheafTensorIso_hom_naturality _ _ _ _
    (Opens.grothendieckTopology ↥(schemeULift X))
    ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
      (Opens.grothendieckTopology ↥X))
    (schemeOpensEquiv X).functor (schemeOpensEquiv_functor_isContinuous X)
    (schemeOpensEquiv_functor_isCocontinuous_inst X) (schemeULift X).sheaf
    (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 (schemeULiftRingMap X) hφ
    inferInstance inferInstance (induced_hasWeakSheafify_inst X)
    (induced_wEqualsLocallyBijective_inst X) a a b b' (𝟙 a) g
  simp only [CategoryTheory.Functor.map_id, CategoryTheory.NatTrans.id_app,
    CategoryTheory.Category.id_comp] at h
  exact h

/-- The module equivalence to the lifted scheme commutes with the tensor product of
sheaves of modules, naturally in both variables: tensoring sheaves of modules on the
lifted Zariski site and then transporting to the lifted scheme is transporting and
then tensoring there. -/
theorem schemeULiftModuleEquiv_sheafTensorComparison (X : Scheme.{u}) :
    ∃ ε : (∀ (a b : SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)),
      (schemeULiftModuleEquiv X).functor.obj
          (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj a).obj b) ≅
        ((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).obj
          ((schemeULiftModuleEquiv X).functor.obj a)).obj
          ((schemeULiftModuleEquiv X).functor.obj b)),
    (∀ {a a' : SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
      (f : a ⟶ a') (b : SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)),
      (schemeULiftModuleEquiv X).functor.map
          (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).map f).app b) ≫
        (ε a' b).hom =
      (ε a b).hom ≫
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).map
          ((schemeULiftModuleEquiv X).functor.map f)).app
          ((schemeULiftModuleEquiv X).functor.obj b))) ∧
    (∀ (a : SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
      {b b' : SheafOfModules.{u + 1}
        (Stacks.SheafOfModules.Tensor.ringSheaf.{u + 1, u + 1, u + 1}
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)}
      (g : b ⟶ b'),
      (schemeULiftModuleEquiv X).functor.map
          (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj a).map g) ≫
        (ε a b').hom =
      (ε a b).hom ≫
        (((Stacks.SheafOfModules.Tensor.sheafTensor.{u + 1, u + 1, u + 1, u + 1, u + 1}
            (schemeULift X).sheaf).obj ((schemeULiftModuleEquiv X).functor.obj a)).map
          ((schemeULiftModuleEquiv X).functor.map g))) :=
  ⟨fun a b => schemeULiftTensorIso X a b,
    fun f b => schemeULiftTensorIso_naturality_left X f b,
    schemeULiftTensorIso_naturality_right X⟩

/-- If the `m`-th derived global sections of the transport of `N` to the lifted scheme vanish,
then the `m`-th cohomology of `N` over the whole space on the lifted Zariski site vanishes. -/
theorem schemeULiftModuleEquiv_isZero_moduleCohomology_top (X : Scheme.{u})
    [HasSheafify (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X) :
      GrothendieckTopology (AsSmall.{u + 1} X.Opens)) AddCommGrpCat.{u + 1}]
    [(AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology X) :
      GrothendieckTopology (AsSmall.{u + 1} X.Opens)).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [EnoughInjectives (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))]
    (N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) (m : ℕ)
    (h : Limits.IsZero (((Stacks.Cohomology.AffineBase.moduleGlobalSections
      (schemeULift X)).rightDerived m).obj ((schemeULiftModuleEquiv X).functor.obj N))) :
    Limits.IsZero (Stacks.Cohomology.moduleCohomology
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
      ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj ⊤) m N) := by
  haveI : (schemeOpensEquiv X).symm.functor.IsContinuous
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X))
      (Opens.grothendieckTopology ↥(schemeULift X)) :=
    schemeOpensEquiv_inverse_isContinuous X
  haveI : (schemeOpensEquiv X).symm.inverse.IsContinuous
      (Opens.grothendieckTopology ↥(schemeULift X))
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology ↥X)) :=
    schemeOpensEquiv_functor_isContinuous X
  have htop : (schemeOpensEquiv X).functor.obj ⊤ =
      (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj ⊤ := by
    show (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor.obj
      ((uliftOpensFunctor ↥X).obj ⊤) = _
    congr 1
    apply Opens.ext
    ext x
    exact ⟨fun _ => trivial, fun _ => ⟨ULift.up x, trivial, rfl⟩⟩
  rw [← htop]
  let E : ModuleCat.{u + 1}
        ((TauCeti.SheafOfModules.ringCatSheaf
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj
          (Opposite.op ((schemeOpensEquiv X).functor.obj ⊤))) ≌
      ModuleCat.{u + 1} ((schemeULift X).ringCatSheaf.obj.obj (Opposite.op ⊤)) :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv
      ((schemeULiftRingTransport X).iso (Opposite.op ⊤))
  haveI : E.functor.PreservesHomology := Functor.preservesHomologyOfExact _
  let A : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) ⥤
      (schemeULift X).Modules := (schemeULiftModuleEquiv X).functor
  haveI : A.IsEquivalence := inferInstanceAs (schemeULiftModuleEquiv X).functor.IsEquivalence
  haveI : A.Additive := schemeULiftModuleEquiv_functor_additive X
  let F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1) ⥤
      ModuleCat.{u + 1} ((TauCeti.SheafOfModules.ringCatSheaf
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj
        (Opposite.op ((schemeOpensEquiv X).functor.obj ⊤))) :=
    SheafOfModules.evaluation _ _
  haveI : F.Additive := Stacks.SheafOfModulesEvaluation.evaluation_additive _ _
  haveI : E.functor.Additive := ModuleCat.restrictScalarsEquivalenceOfRingEquiv_additive
    ((schemeULiftRingTransport X).iso (Opposite.op ⊤))
  let F' : (schemeULift X).Modules ⥤
      ModuleCat.{u + 1} ((schemeULift X).ringCatSheaf.obj.obj (Opposite.op ⊤)) :=
    Stacks.Cohomology.AffineBase.moduleGlobalSections (schemeULift X)
  haveI : F'.Additive :=
    Stacks.Cohomology.AffineBase.moduleGlobalSections_additive (schemeULift X)
  have sq : A ⋙ F' ≅ F ⋙ E.functor := Iso.refl _
  have h2 := (Stacks.UniverseLift.isZero_rightDerived_obj_iff_of_square A F F' E.functor
    sq N m).1 h
  exact h2

/-- How a scheme `X'` in universe `u + 1` presents the scheme `X` of universe `u`: the same
space, the same opens and sections up to isomorphism, and affine opens stay affine. -/
structure SchemeLiftDescription (X : Scheme.{u}) (X' : Scheme.{u + 1}) where
  /-- The homeomorphism of underlying spaces. -/
  pt : X' ≃ₜ X
  /-- The open of `X'` corresponding to an open of `X`. -/
  up : X.Opens → X'.Opens
  mem_up : ∀ (U : X.Opens) (x : X'), x ∈ up U ↔ pt x ∈ U
  up_mono : ∀ {U V : X.Opens}, U ≤ V → up U ≤ up V
  /-- The sections over corresponding opens agree. -/
  sec : ∀ U : X.Opens, Γ(X, U) ≃+* Γ(X', up U)
  sec_res : ∀ {U V : X.Opens} (h : U ≤ V) (s : Γ(X, V)),
    sec U (X.presheaf.map (homOfLE h).op s) = X'.presheaf.map (homOfLE (up_mono h)).op (sec V s)
  affine : ∀ U : X.Opens, IsAffineOpen U → IsAffineOpen (up U)

private lemma uliftOpensFunctor_obj_inverse_obj (X : Scheme.{u}) (U : X.Opens) :
    (uliftOpensFunctor ↥X).obj ((uliftOpensEquiv ↥X).inverse.obj U) = U := by
  apply Opens.ext
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hy
  · intro hx
    exact ⟨ULift.up x, ⟨x, hx, rfl⟩, rfl⟩

/-- The universe lift of a scheme presents the scheme. -/
theorem nonempty_schemeULift_liftDescription (X : Scheme.{u}) :
    Nonempty (SchemeLiftDescription X (schemeULift X)) := by
  refine ⟨{
    pt := Homeomorph.ulift
    up := fun U => (uliftOpensEquiv ↥X).inverse.obj U
    mem_up := fun U x => ⟨by
      rintro ⟨y, hy, rfl⟩
      exact hy, fun h => ⟨x.down, h, rfl⟩⟩
    up_mono := fun h => Set.image_mono h
    sec := fun U => (asIso (X.presheaf.map
      (eqToHom (uliftOpensFunctor_obj_inverse_obj X U)).op)).commRingCatIsoToRingEquiv.trans
        ULift.ringEquiv.symm
    sec_res := fun {U V} h s => ?_
    affine := fun U hU => ?_ }⟩
  · change ULift.up.{u + 1} ((X.presheaf.map (homOfLE h).op ≫
        X.presheaf.map (eqToHom (uliftOpensFunctor_obj_inverse_obj X U)).op).hom s) =
      ULift.up.{u + 1} ((X.presheaf.map (eqToHom (uliftOpensFunctor_obj_inverse_obj X V)).op ≫
        X.presheaf.map ((uliftOpensFunctor ↥X).map (homOfLE (Set.image_mono h :
          (uliftOpensEquiv ↥X).inverse.obj U ≤ (uliftOpensEquiv ↥X).inverse.obj V))).op).hom s)
    rw [← Functor.map_comp, ← Functor.map_comp]
    rfl
  · let e1 : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
        Spec.locallyRingedSpaceObj Γ(X, U) :=
      Scheme.forgetToLocallyRingedSpace.mapIso hU.isoSpec
    let e2 : (X.toLocallyRingedSpace.restrict U.isOpenEmbedding).ulift.{u + 1} ≅
        (Spec.locallyRingedSpaceObj Γ(X, U)).ulift.{u + 1} :=
      ⟨LocallyRingedSpace.uliftMap.{u + 1} e1.hom, LocallyRingedSpace.uliftMap.{u + 1} e1.inv,
        (LocallyRingedSpace.uliftMap_comp _ _).symm.trans
          ((congrArg LocallyRingedSpace.uliftMap.{u + 1} (Iso.hom_inv_id e1)).trans
            LocallyRingedSpace.uliftMap_id),
        (LocallyRingedSpace.uliftMap_comp _ _).symm.trans
          ((congrArg LocallyRingedSpace.uliftMap.{u + 1} (Iso.inv_hom_id e1)).trans
            LocallyRingedSpace.uliftMap_id)⟩
    have hEq : (locallyRingedSpaceULift X.toLocallyRingedSpace).restrict
          ((uliftOpensEquiv ↥X.toLocallyRingedSpace).inverse.obj U).isOpenEmbedding =
        (X.toLocallyRingedSpace.ulift.{u + 1}).restrict
          ((uliftOpensEquiv ↥X.toLocallyRingedSpace).inverse.obj U).isOpenEmbedding := by
      congr
      all_goals exact locallyRingedSpaceULift_eq_ulift _
    let e := (eqToIso hEq).trans ((uliftRestrictIso X.toLocallyRingedSpace U).symm.trans
      (e2.trans (uliftSpecIso Γ(X, U))))
    let f : Scheme.Opens.toScheme (X := schemeULift X) ((uliftOpensEquiv ↥X).inverse.obj U) ≅
        Spec (CommRingCat.uliftFunctor.{u + 1}.obj Γ(X, U)) :=
      Scheme.forgetToLocallyRingedSpace.preimageIso e
    exact IsAffine.of_isIso f.hom

end HodgeAtoms.SchemeEtaleZariski
