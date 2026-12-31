module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_twistPullbackIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_β_section_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.sections_map_pulls_O1_pullbackHom_UQ
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Classifying
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.BaseChange
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.pullbackCompIsoId_section_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.free_bundle_fibre_iso.section_transport

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open ProjectiveBundles.projectiveBundle

namespace HodgeAtoms

/-- A factorisation of `q` through the pullback along a section `s` of `π`, evaluated on a global
section. -/
private theorem sectionPullback_section {T P : Scheme.{u}} (s : T ⟶ P) (π : P ⟶ T) (hs : s ≫ π = 𝟙 T)
    {F M : T.Modules} {O : P.Modules} (uq : (Scheme.Modules.pullback π).obj F ⟶ O)
    (σ : (Scheme.Modules.pullback s).obj O ⟶ M) (q : F ⟶ M)
    (h : (Scheme.Modules.pullbackCompIsoId hs).inv.app F ≫ (Scheme.Modules.pullback s).map uq ≫ σ = q)
    (t : Γ(F, ⊤)) :
    σ.app ⊤ (s.pullbackSectionsLE O ⊤ ⊤ (by simp)
      (uq.app ⊤ (π.pullbackSectionsLE F ⊤ ⊤ (by simp) t))) = q.app ⊤ t := by
  have h1 := Stack.pullbackCompIsoId_section_apply π s hs F ⊤ (by simp) t
  have h2 : s.pullbackSectionsLE ((Scheme.Modules.pullback π).obj F) ⊤ ⊤ (by simp)
      (π.pullbackSectionsLE F ⊤ ⊤ (by simp) t) =
        ((Scheme.Modules.pullbackCompIsoId hs).inv.app F).app ⊤ t :=
    (congrArg (s.pullbackSectionsLE ((Scheme.Modules.pullback π).obj F) ⊤ ⊤ (by simp))
      (Scheme.Hom.pullbackSectionsLE_top π F t)).trans h1.symm
  have h3 := Scheme.Hom.pullbackSectionsLE_naturality s ((Scheme.Modules.pullback π).obj F) ⊤ ⊤
    (by simp) uq (π.pullbackSectionsLE F ⊤ ⊤ (by simp) t)
  have h4 := congrArg (fun φ : F ⟶ M ↦ φ.app ⊤ t) h
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h4
  exact ((congrArg (fun z ↦ σ.app ⊤ z) h3.symm).trans
    (congrArg (fun z ↦ σ.app ⊤ (((Scheme.Modules.pullback s).map uq).app ⊤ z)) h2)).trans h4

/-- A comparison of two quotients over a commutative square `p ≫ π = π' ≫ c`, evaluated on the
pullback of a global section. -/
private theorem squarePullback_section {X Y P Q : Scheme.{u}} (p : Q ⟶ P) (π : P ⟶ Y) (π' : Q ⟶ X)
    (c : X ⟶ Y) (hp : p ≫ π = π' ≫ c) {F : Y.Modules} {F' : X.Modules} {O : P.Modules}
    {O' : Q.Modules} (uq : (Scheme.Modules.pullback π).obj F ⟶ O)
    (τ : (Scheme.Modules.pullback p).obj O ⟶ O') (e : (Scheme.Modules.pullback c).obj F ⟶ F')
    (uq' : (Scheme.Modules.pullback π').obj F' ⟶ O')
    (h : (Scheme.Modules.pullbackComp p π).inv.app F ≫ (Scheme.Modules.pullback p).map uq ≫ τ =
      (Scheme.Modules.pullbackCongr hp).hom.app F ≫ (Scheme.Modules.pullbackComp π' c).inv.app F ≫
        (Scheme.Modules.pullback π').map e ≫ uq') (s : Γ(F, ⊤)) :
    τ.app ⊤ (p.pullbackSectionsLE O ⊤ ⊤ (by simp)
        (uq.app ⊤ (π.pullbackSectionsLE F ⊤ ⊤ (by simp) s))) =
      uq'.app ⊤ (π'.pullbackSectionsLE F' ⊤ ⊤ (by simp)
        (e.app ⊤ (c.pullbackSectionsLE F ⊤ ⊤ (by simp) s))) := by
  have h1 := factoredPullback_section p π rfl uq τ s
  have h2 := factoredPullback_section π' c hp e uq' s
  have h3 := congrArg (fun φ : (Scheme.Modules.pullback (p ≫ π)).obj F ⟶ O' ↦
    φ.app ⊤ ((p ≫ π).pullbackSectionsLE F ⊤ ⊤ (by simp) s)) h
  refine Eq.trans (Eq.trans h1.symm ?_) (h3.trans h2)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine congrArg (fun z ↦ τ.app ⊤ (((Scheme.Modules.pullback p).map uq).app ⊤
      (((Scheme.Modules.pullbackComp p π).inv.app F).app ⊤ z))) ?_
  exact Scheme.Hom.pullbackSectionsLE_congr (p ≫ π) F ⊤ ⊤ (by simp) rfl s

/-- Section formula for TauCeti's classifying map of an invertible quotient. -/
@[blueprint "sections_map_pulls_O1_section_formula"]
theorem sectionsMapPullsO1_section_formula {X Y : Scheme.{u}} (c : X ⟶ Y)
    (F : Y.Modules) [F.IsQuasicoherent] (L : InvertibleSheaf X)
    (β : F ≅ (Scheme.Modules.pushforward c).obj L.obj) :
    let ψ := (Scheme.Modules.pullback c).map β.hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction c).counit.app L.obj
    ∀ [Epi ψ],
    let Fq : QuasicoherentSheaf Y := ⟨F, inferInstance⟩
    let hpb : ((QuasicoherentSheaf.pullback c).obj Fq).obj = (Scheme.Modules.pullback c).obj F :=
      QuasicoherentSheaf.pullback_obj_obj c Fq
    let ψQ : ((QuasicoherentSheaf.pullback c).obj Fq).obj ⟶ L.obj := (eqToIso hpb).hom ≫ ψ
    let _hEpiψQ : Epi ψQ :=
      epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (eqToIso hpb))) ‹Epi ψ›
    let gQ := @classifyingMap Y X c Fq L ψQ _hEpiψQ
    let T := (twistingSheaf Y F 1).obj
    ∃ δQ : (Scheme.Modules.pullback gQ).obj T ≅ L.obj,
      ∀ v : Γ(L.obj, ⊤), δQ.hom.app ⊤
        (gQ.pullbackSectionsLE T ⊤ ⊤ (by simp)
          ((universalQuotient Y F).app ⊤
            ((projection Y F).pullbackSectionsLE F ⊤ ⊤ (by simp) (β.inv.app ⊤ v)))) = v :=
  fun {_hEpi} => by
  let ψ : (Scheme.Modules.pullback c).obj F ⟶ L.obj :=
    (Scheme.Modules.pullback c).map β.hom ≫
      (Scheme.Modules.pullbackPushforwardAdjunction c).counit.app L.obj
  let Fq : QuasicoherentSheaf Y := ⟨F, inferInstance⟩
  have hpb : ((QuasicoherentSheaf.pullback c).obj Fq).obj = (Scheme.Modules.pullback c).obj F :=
    QuasicoherentSheaf.pullback_obj_obj c Fq
  let ψQ : ((QuasicoherentSheaf.pullback c).obj Fq).obj ⟶ L.obj := (eqToIso hpb).hom ≫ ψ
  have hEpiψQ : Epi ψQ :=
    epi_comp' (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom (eqToIso hpb))) _hEpi
  have := hEpiψQ
  let gQ : X ⟶ ProjectiveBundles.projectiveBundle Y F :=
    @classifyingMap Y X c Fq L ψQ hEpiψQ
  let T : (ProjectiveBundles.projectiveBundle Y F).Modules :=
    (twistingSheaf Y F 1).obj
  have hgQ : gQ = sectionOfQuotient L ψQ ≫ pullbackHom c Fq :=
    classifyingMap_def c Fq L ψQ
  let twistIso := sectionsMapPullsO1_twistPullbackIso c Fq
  let δQ : (Scheme.Modules.pullback gQ).obj T ≅ L.obj :=
    (Scheme.Modules.pullbackCongr hgQ).app T ≪≫
      (Scheme.Modules.pullbackComp (sectionOfQuotient L ψQ) (pullbackHom c Fq)).symm.app T ≪≫
        (Scheme.Modules.pullback (sectionOfQuotient L ψQ)).mapIso twistIso ≪≫
          sectionOfQuotientTwistIso L ψQ
  refine ⟨δQ, ?_⟩
  intro v
  let sv : Γ(F, ⊤) := β.inv.app ⊤ v
  let u : Γ(T, ⊤) :=
    (universalQuotient Y F).app ⊤ ((projection Y F).pullbackSectionsLE F ⊤ ⊤ (by simp) sv)
  let e : (Scheme.Modules.pullback c).obj F ⟶ ((QuasicoherentSheaf.pullback c).obj Fq).obj :=
    eqToHom (QuasicoherentSheaf.pullback_obj_obj c Fq).symm
  have h1 := factoredPullback_section (sectionOfQuotient L ψQ) (pullbackHom c Fq) hgQ twistIso.hom
    (sectionOfQuotientTwistIso L ψQ).hom u
  have h2 := squarePullback_section (pullbackHom c Fq) (projection Y F)
    (projection X ((QuasicoherentSheaf.pullback c).obj Fq).obj) c (pullbackHom_projection c Fq)
    (universalQuotient Y F) twistIso.hom e
    (universalQuotient X ((QuasicoherentSheaf.pullback c).obj Fq).obj)
    (sectionsMapPullsO1_pullbackHom_UQ c Fq) sv
  have h3 := sectionPullback_section (sectionOfQuotient L ψQ)
    (projection X ((QuasicoherentSheaf.pullback c).obj Fq).obj) (sectionOfQuotient_projection L ψQ)
    (universalQuotient X ((QuasicoherentSheaf.pullback c).obj Fq).obj)
    (sectionOfQuotientTwistIso L ψQ).hom ψQ (pullback_universalQuotient_sectionOfQuotient L ψQ)
    (e.app ⊤ (c.pullbackSectionsLE F ⊤ ⊤ (by simp) sv))
  have he₀ : ∀ {A B M : X.Modules} (h : A = B) (φ : B ⟶ M),
      eqToHom h.symm ≫ (eqToIso h).hom ≫ φ = φ := by
    rintro A _ M rfl φ
    simp
  have he : e ≫ ψQ = ψ := he₀ hpb ψ
  have happ : ∀ {A B M : X.Modules} (a : A ⟶ B) (q : B ⟶ M) (t : Γ(A, ⊤)),
      q.app ⊤ (a.app ⊤ t) = (a ≫ q).app ⊤ t := by
    intro A B M a q t
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  have h4 : Scheme.Modules.Hom.app ψQ ⊤ (e.app ⊤ (c.pullbackSectionsLE F ⊤ ⊤ (by simp) sv)) =
      ψ.app ⊤ (c.pullbackSectionsLE F ⊤ ⊤ (by simp) sv) :=
    (happ e ψQ _).trans (congrArg (fun φ : (Scheme.Modules.pullback c).obj F ⟶ L.obj ↦
      φ.app ⊤ (c.pullbackSectionsLE F ⊤ ⊤ (by simp) sv)) he)
  exact h1.trans ((congrArg (fun z ↦ (sectionOfQuotientTwistIso L ψQ).hom.app ⊤
    ((sectionOfQuotient L ψQ).pullbackSectionsLE _ ⊤ ⊤ (by simp) z)) h2).trans
      (h3.trans (h4.trans (sectionsMapPullsO1_β_section_recovery c F L β v))))

end HodgeAtoms
