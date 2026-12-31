module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf1
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_comparison
import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.HilbertGraph

/-- The comparison `f^* g^* M ⟶ k^* M` for `f ≫ g = k` on global sections. -/
local notation3 "cmp(" f ", " g ", " h ", " M ")" => fun z =>
  Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr h).hom.app M) ⊤
    (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp f g).hom.app M) ⊤ z)

variable {C M Q : Scheme.{0}} {π : C ⟶ M} (p : C ⟶ Q) (O : InvertibleSheaf Q)
  {A : InvertibleSheaf C} {P : Over M}
  (ψ : (Scheme.Modules.pullback (pullback.fst π P.hom)).obj ((InvertibleSheaf.pullback p).obj O).obj ≅
    (Scheme.Modules.pullback (pullback.fst π P.hom)).obj A.obj)

/-- An isomorphism of line bundles over the scheme of isomorphisms induces, on a curve mapping to
it, an isomorphism from the pullback of the line bundle of the frame space, given on sections by the
universal isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_sections_pull"]
theorem exists_iso_of_lineIso {X : Scheme.{0}} (t : X ⟶ C) (m : X ⟶ pullback π P.hom)
    (hm : m ≫ pullback.fst π P.hom = t) (jP : X ⟶ Q) (hjP : t ≫ p = jP) {N : X.Modules}
    (Λ : (Scheme.Modules.pullback t).obj A.obj ≅ N) :
    ∃ θ : (Scheme.Modules.pullback jP).obj O.obj ≅ N, ∀ x : Γ(O.obj, ⊤),
      Scheme.Modules.Hom.app θ.hom ⊤ (jP.pullbackSectionsLE O.obj ⊤ ⊤ jP.preimage_top.ge x) =
      Scheme.Modules.Hom.app Λ.hom ⊤ (cmp(m, pullback.fst π P.hom, hm, A.obj)
        (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
          ((pullback.fst π P.hom).pullbackSectionsLE ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge
              (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge x))))) := by
  let L := (InvertibleSheaf.pullback p).obj O
  let c : ∀ K : C.Modules, (Scheme.Modules.pullback m).obj
      ((Scheme.Modules.pullback (pullback.fst π P.hom)).obj K) ≅ (Scheme.Modules.pullback t).obj K :=
    fun K => (Scheme.Modules.pullbackComp m (pullback.fst π P.hom)).app K ≪≫
      (Scheme.Modules.pullbackCongr hm).app K
  let k : (Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback p).obj O.obj) ≅
      (Scheme.Modules.pullback jP).obj O.obj :=
    (Scheme.Modules.pullbackComp t p).app O.obj ≪≫ (Scheme.Modules.pullbackCongr hjP).app O.obj
  let μ : (Scheme.Modules.pullback t).obj L.obj ≅ (Scheme.Modules.pullback t).obj A.obj :=
    (c L.obj).symm ≪≫ (Scheme.Modules.pullback m).mapIso ψ ≪≫ c A.obj
  have hμ : (c L.obj).hom ≫ μ.hom = (Scheme.Modules.pullback m).map ψ.hom ≫ (c A.obj).hom := by
    simp [μ]
  let θ : (Scheme.Modules.pullback jP).obj O.obj ≅ N := k.symm ≪≫ μ ≪≫ Λ
  have hθ : k.hom ≫ θ.hom = μ.hom ≫ Λ.hom := Iso.hom_inv_id_assoc k (μ.hom ≫ Λ.hom)
  refine ⟨θ, fun x => ?_⟩
  let y := p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge x
  let z := (pullback.fst π P.hom).pullbackSectionsLE L.obj ⊤ ⊤ (Scheme.Hom.preimage_top _).ge y
  have h1 := pullback_comparison_section t p jP hjP O.obj x
  have h2 := pullback_comparison_section m (pullback.fst π P.hom) t hm L.obj y
  have h3 := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
    (t.pullbackSectionsLE L.obj ⊤ ⊤ t.preimage_top.ge y)) hθ
  have h4 := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
    (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge z)) hμ
  have h5 := Scheme.Hom.pullbackSectionsLE_naturality m _ ⊤ ⊤ m.preimage_top.ge ψ.hom z
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h3
  simp only [c, Iso.trans_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply] at h4
  have h6 : Scheme.Modules.Hom.app μ.hom ⊤ (t.pullbackSectionsLE L.obj ⊤ ⊤ t.preimage_top.ge y) =
      cmp(m, pullback.fst π P.hom, hm, A.obj)
        (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤ z)) :=
    (congrArg (Scheme.Modules.Hom.app μ.hom ⊤) h2).symm.trans
      (h4.trans (congrArg (cmp(m, pullback.fst π P.hom, hm, A.obj)) h5))
  exact (congrArg (Scheme.Modules.Hom.app θ.hom ⊤) h1).symm.trans
    (h3.trans (congrArg (Scheme.Modules.Hom.app Λ.hom ⊤) h6))

variable (r : (relativeLineIsomorphismFunctor C M π ((InvertibleSheaf.pullback p).obj O)
    A).RepresentableBy P) (hψ : ψ = r.homEquiv (𝟙 P))

include r hψ

/-- A curve cartesian over `C`, with an isomorphism between the pullback of the line bundle of the
frame space and that of `A`, is a point of the scheme of isomorphisms, and the universal isomorphism
pulls back to the given one on sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_sections_exists"]
theorem exists_lineIso_sections_point {X S : Scheme.{0}} (πX : X ⟶ S) (a₁ : S ⟶ M) (t : X ⟶ C)
    (h : IsPullback t πX π a₁) (jP : X ⟶ Q) (hjP : t ≫ p = jP) {N : X.Modules}
    (θ : (Scheme.Modules.pullback jP).obj O.obj ≅ N)
    (Λ : (Scheme.Modules.pullback t).obj A.obj ≅ N) :
    ∃ (g : S ⟶ P.left) (_ : g ≫ P.hom = a₁) (m : X ⟶ pullback π P.hom)
      (hm : m ≫ pullback.fst π P.hom = t), IsPullback m πX (pullback.snd π P.hom) g ∧
      ∀ x : Γ(O.obj, ⊤),
        Scheme.Modules.Hom.app Λ.hom ⊤ (cmp(m, pullback.fst π P.hom, hm, A.obj)
          (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
            ((pullback.fst π P.hom).pullbackSectionsLE ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤
              (Scheme.Hom.preimage_top _).ge
                (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge x))))) =
        Scheme.Modules.Hom.app θ.hom ⊤ (jP.pullbackSectionsLE O.obj ⊤ ⊤ jP.preimage_top.ge x) := by
  let L := (InvertibleSheaf.pullback p).obj O
  let k : (Scheme.Modules.pullback t).obj ((Scheme.Modules.pullback p).obj O.obj) ≅
      (Scheme.Modules.pullback jP).obj O.obj :=
    (Scheme.Modules.pullbackComp t p).app O.obj ≪≫ (Scheme.Modules.pullbackCongr hjP).app O.obj
  let μ : (Scheme.Modules.pullback t).obj L.obj ≅ (Scheme.Modules.pullback t).obj A.obj :=
    k ≪≫ θ ≪≫ Λ.symm
  have hμ : μ.hom ≫ Λ.hom = k.hom ≫ θ.hom :=
    (Category.assoc _ _ _).trans (congrArg (k.hom ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (θ.hom ≫ ·) Λ.inv_hom_id).trans (Category.comp_id _))))
  obtain ⟨g, hg, m, hm, hpb, hsec⟩ := exists_lineIso_point r ψ hψ πX a₁ t h μ
  refine ⟨g, hg, m, hm, hpb, fun x => ?_⟩
  let y := p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge x
  have h1 := pullback_comparison_section t p jP hjP O.obj x
  have h3 := congrArg (fun q => Scheme.Modules.Hom.app q ⊤
    (t.pullbackSectionsLE L.obj ⊤ ⊤ t.preimage_top.ge y)) hμ
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h3
  exact (congrArg (Scheme.Modules.Hom.app Λ.hom ⊤) (hsec y)).trans
    (h3.trans (congrArg (Scheme.Modules.Hom.app θ.hom ⊤) h1))

/-- A point of the scheme of isomorphisms over a given curve is determined by the images of
generating sections of the line bundle of the frame space. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.line_iso_sections_unique"]
theorem lineIso_sections_point_unique {X S : Scheme.{0}} (πX : X ⟶ S) (t : X ⟶ C)
    (g g' : S ⟶ P.left) (hg : g ≫ P.hom = g' ≫ P.hom) (m m' : X ⟶ pullback π P.hom)
    (hm : m ≫ pullback.fst π P.hom = t) (hm' : m' ≫ pullback.fst π P.hom = t)
    (h : IsPullback m πX (pullback.snd π P.hom) g)
    (h' : IsPullback m' πX (pullback.snd π P.hom) g')
    {I : Type} (x : I → Γ(O.obj, ⊤)) (hx : ⨆ i, O.obj.nonvanishingLocus (x i) = ⊤)
    {N : X.Modules} (Λ : (Scheme.Modules.pullback t).obj A.obj ≅ N)
    (heq : ∀ i, Scheme.Modules.Hom.app Λ.hom ⊤ (cmp(m, pullback.fst π P.hom, hm, A.obj)
        (m.pullbackSectionsLE _ ⊤ ⊤ m.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
          ((pullback.fst π P.hom).pullbackSectionsLE ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge
              (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (x i)))))) =
      Scheme.Modules.Hom.app Λ.hom ⊤ (cmp(m', pullback.fst π P.hom, hm', A.obj)
        (m'.pullbackSectionsLE _ ⊤ ⊤ m'.preimage_top.ge (Scheme.Modules.Hom.app ψ.hom ⊤
          ((pullback.fst π P.hom).pullbackSectionsLE ((InvertibleSheaf.pullback p).obj O).obj ⊤ ⊤
            (Scheme.Hom.preimage_top _).ge
              (p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (x i))))))) : g = g' := by
  have hi : IsIso Λ.hom := Λ.isIso_hom
  have hinj : Function.Injective (Scheme.Modules.Hom.app Λ.hom ⊤) :=
    (ConcreteCategory.bijective_of_isIso _).injective
  exact lineIso_point_unique r ψ hψ πX t g g' hg m m' hm hm' h h'
    (fun i => p.pullbackSectionsLE O.obj ⊤ ⊤ p.preimage_top.ge (x i))
    (O.iSup_nonvanishingLocus_pullbackSectionsLE_eq_top x hx p) fun i => hinj (heq i)

end HodgeAtoms.HilbertGraph
