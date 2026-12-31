module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import TauCeti.AlgebraicGeometry.Scheme.Normal
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.finite_scheme_representable_precompose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.stack_points_preimage_image_of_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.normal_components.irreducible_component_open_integral
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- A finite scheme cover with normal Noetherian source of a stack with irreducible point
space can be refined to one with integral normal source. -/
@[blueprint "finite_normal_cover_of_normal_source"]
theorem finiteNormalCoverOfNormalSource
    {B : Scheme.{u}}
    (S : StackOver B)
    (hS : letI : TopologicalSpace (dmFiniteTypeProperStacks.points S.X) :=
            dmFiniteTypeProperStacks.pointsTopology S.X
          IrreducibleSpace (dmFiniteTypeProperStacks.points S.X))
    (N : Over B)
    (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) S)
    (hCover : IsFiniteSurjectiveSchemeCoverDMStack S N p)
    (hNorm : IsNormalScheme N.left)
    (hNoeth : IsNoetherian N.left) :
    ∃ (Z' : Over B)
      (p' : StackOver.Hom
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z'.hom))) S),
      IsIntegral Z'.left ∧
      IsNormalScheme Z'.left ∧
      IsFiniteSurjectiveSchemeCoverDMStack S Z' p' := by
  classical
  obtain ⟨hDM, hSep, hFT, hSepN, hLFTN, hQCN, hFin, hSurj⟩ := hCover
  let t : StackInGroupoids.Hom (schemeStack N.left) S.X := p.left
  let f : N.left → StackPoints S.X := StackPoints.ofScheme t
  let : IrreducibleSpace (StackPoints S.X) := hS
  obtain ⟨A, _, _⟩ := (show StackOver.IsFiniteType S from hFT).exists_atlas
  let a : StackInGroupoids.Hom (schemeStack A.U) S.X := A.map
  have hquot : Topology.IsQuotientMap (StackPoints.ofScheme a) := by
    have ha : Continuous (StackPoints.ofScheme a) ∧ IsOpenMap (StackPoints.ofScheme a) ∧
        Function.Surjective (StackPoints.ofScheme a) :=
      points_atlas_and_space_agreement.2 (X := S.X) A
    exact ha.2.1.isQuotientMap ha.1 ha.2.2
  -- The atlas tests closedness. Use the finite scheme pullback itself as presentation.
  have hclosed : IsClosedMap f := by
    intro C hC
    apply ((Topology.isQuotientMap_iff_isClosed.mp hquot).2 _).mpr
    obtain ⟨R, _, W, e, hW⟩ := hFin.2.2 A.U a
    let π : EtalePresentation R.space := ⟨W, e.hom, EtaleAtlas.of_isIso e.hom⟩
    dsimp only [f]
    rw [StackPoints.preimage_image_of_presentation t a R π C]
    let g := yoneda.preimage (π.a ≫ R.toBase)
    let h := yoneda.preimage (π.a ≫ R.toSource)
    have : IsFinite g := hW
    exact g.isClosedMap _ (hC.preimage h.continuous)
  have honto : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := hquot.surjective y
    obtain ⟨R, hR⟩ := hSurj.2.2 A.U a
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Surjective) R.toBase).mp hR
    have hx : x ∈ StackPoints.ofScheme a ⁻¹' (StackPoints.ofScheme t '' Set.univ) := by
      rw [StackPoints.preimage_image_of_presentation t a R π Set.univ]
      obtain ⟨w, hw⟩ := hπ.1 x
      exact ⟨w, Set.mem_univ _, hw⟩
    obtain ⟨n, _, hn⟩ := hx
    exact ⟨n, hn⟩
  -- The images of the finitely many components are a closed cover.
  have hdom : ∃ C ∈ irreducibleComponents N.left, Set.univ ⊆ f '' C := by
    have hfc := (finite_irreducibleComponents_of_isNoetherian (X := N.left)).image
      (fun C => f '' C)
    have hcov : Set.univ ⊆ ⋃₀ (↑hfc.toFinset : Set (Set (StackPoints S.X))) := by
      rw [hfc.coe_toFinset]
      intro y _
      obtain ⟨x, rfl⟩ := honto y
      exact Set.mem_sUnion_of_mem (Set.mem_image_of_mem f mem_irreducibleComponent)
        (Set.mem_image_of_mem _ (irreducibleComponent_mem_irreducibleComponents x))
    obtain ⟨D, hD, h⟩ := isIrreducible_iff_sUnion_isClosed.mp
      (IrreducibleSpace.isIrreducible_univ (StackPoints S.X)) hfc.toFinset
      (by
        intro D hD
        obtain ⟨C, hC, rfl⟩ := hfc.mem_toFinset.mp hD
        exact hclosed _ (isClosed_of_mem_irreducibleComponents _ hC)) hcov
    obtain ⟨C, hC, rfl⟩ := hfc.mem_toFinset.mp hD
    exact ⟨C, hC, h⟩
  obtain ⟨C, hC, hdom⟩ := hdom
  let I := Scheme.IdealSheafData.vanishingIdeal
    (X := N.left) ⟨C, isClosed_of_mem_irreducibleComponents C hC⟩
  let i := I.subschemeι
  have hi : Set.range i = C := I.range_subschemeι
  obtain ⟨_, hInt, hStalk⟩ := irreducible_component_open_integral N.left
    (fun x => ⟨IsNormalScheme.isDomain_stalk x, IsNormalScheme.isIntegrallyClosed_stalk x⟩) C hC
  have hNorm' : IsNormalScheme I.subscheme :=
    ⟨fun x => (hStalk x).1, fun x => (hStalk x).2⟩
  let Z : Over B := Over.mk (i ≫ N.hom)
  let j : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map N.hom))) :=
    StackOver.Hom.mk' (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i))
      (by
        intro T x
        exact Category.assoc (x.down.as) i N.hom)
  let p' : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) S :=
    Over.homMk (j.left ≫ p.left) (by simp only [Category.assoc, Over.w])
  have hFin' := finiteSchemeRepresentable_precompose t hFin i (by infer_instance)
  refine ⟨Z, p', hInt, hNorm', hDM, hSep, hFT, ?_, ?_, ?_, hFin', ?_⟩
  · exact (inferInstance : IsSeparated (i ≫ N.hom))
  · exact (inferInstance : LocallyOfFiniteType (i ≫ N.hom))
  · exact (inferInstance : QuasiCompact (i ≫ N.hom))
  -- Surjectivity on points gives surjectivity on every scheme test.
  · let t' : StackInGroupoids.Hom (schemeStack I.subscheme) S.X := p'.left
    have hs : Function.Surjective (StackPoints.ofScheme t') := by
      intro y
      obtain ⟨x, hx, rfl⟩ := hdom (Set.mem_univ y)
      have hx' : x ∈ Set.range i := by rw [hi]; exact hx
      obtain ⟨z, rfl⟩ := hx'
      exact ⟨z, StackPoints.ofScheme_precomp t i z⟩
    refine ⟨hFin'.1, hFin'.2.1, ?_⟩
    intro T q
    obtain ⟨R, _, W, e, _⟩ := hFin'.2.2 T q
    let π : EtalePresentation R.space := ⟨W, e.hom, EtaleAtlas.of_isIso e.hom⟩
    refine ⟨R, (holdsViaSome_iff_exists (P := @Surjective) R.toBase).mpr ⟨π, ?_⟩⟩
    apply (surjective_iff _).mpr
    intro x
    obtain ⟨z, hz⟩ := hs (StackPoints.ofScheme q x)
    have hx : x ∈ StackPoints.ofScheme q ⁻¹' (StackPoints.ofScheme t' '' Set.univ) :=
      ⟨z, Set.mem_univ _, hz⟩
    have heq := StackPoints.preimage_image_of_presentation
      (X := S.X) (U := I.subscheme) (T := T) t' q R π Set.univ
    obtain ⟨w, _, hw⟩ := heq.subset hx
    exact ⟨w, hw⟩

end HodgeAtoms.Stack
